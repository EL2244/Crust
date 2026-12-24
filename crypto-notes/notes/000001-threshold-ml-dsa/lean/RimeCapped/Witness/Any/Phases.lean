import RimeCapped.Witness.Any.Begun
import RimeCapped.Witness.Any.Asked
/-! # How the phases of a session can end -/
noncomputable section
namespace RimeCapped.Any.Wit
open Classical Finset Function Common Row RimeCapped.Wit
variable {G : Sharing} {D : Draws G} {O : Ora D} {key : Key G} {P : Plan G} {W W' : World G} {msg : Bytes} {mute skip : Finset (Party G)}

variable (key P) in
/-- A session may begin: the plan fits the state of the holders, and the corrupt signers start anew. -/
structure Start (W : World G) : Prop where
  (shown : P.shown = key.shown) (key : W.1.key = some P.t) (gid : W.1.gid = some P.gid) (length : W.1.sessions.length = P.first)
  crew : W.2 = keyed P.t P.gid
variable (P) in
/-- The books of the signer at the place n, and its session. -/
def World.books (W : World G) (n : Fin G.ρ.T) : Books G.ρ := (W.side P n).books (P.S.at n)
theorem World.Has.held {n u b} (H : W.Has P n u b) : held W.1 W.2 P.S P.first n = some (P.S.at n, u) := H.session
/-- The books after Open. -/
def afterOpen (b : Books G.ρ) : Books G.ρ := (b.opened G.ρ.ns).drawn G.ρ.K
variable (O P) in
/-- The session stopped at Commit or at Open. -/
structure Stopped (W W' : World G) : Prop where
  frame : Frame P W.1 W'.1 (fun _ => False) fun _ => False
  unflagged : ∀ n i u r, held W'.1 W'.2 P.S P.first n ≠ some (i, .flagged u r)
  why : (∃ n tk, O.commit (P.S.at n) P.a.2 P.gid tk = none) ∨ ((∃ n, ¬ Room (W.books P n)) ∧ W'.1.sessions.length = P.first + #P.S.honest ∧
    ∀ n, W'.books P n = if Room (W.books P n) then afterOpen (W.books P n) else (W.books P n).closed ∅)
/-- All signers have passed Reveal. -/
structure Shown (B : Begun O P) (msg : Bytes) (mute : Finset (Party G)) (W W' : World G) : Prop where
  room : ∀ n, Room (W.books P n)
  has : ∀ n, W'.Has P n (.revealed (B.revealed (W.books P n).next (O.mu (.of P.a P.t) msg) mute n)) (afterOpen (W.books P n))
  frame : Frame P W.1 W'.1 (fun m => m = msg ∧ P.S.honest.Nonempty) fun _ => False
  length : W'.1.sessions.length = P.first + #P.S.honest
  read : ∀ n, P.S.at n ∉ G.C.1 → let mu := O.mu (.of P.a P.t) msg
    .inl (take 64 (O.H (PK.of P.a P.t).encode) ++ msg) ∈ O.dom ∧ cell (.view3 (O.C (.view2 B.vw B.sd B.es)) mu (B.told mute n)) ∈ O.dom ∧
      ∀ l ∈ P.S.honest.erase (P.S.at n), TagRead O (B.last mu mute n) (P.S.at n) l
theorem Crewed.holder {n u b} {m : Move G} {v} (c : Crewed O key P (Wit.send D P n m) W v W') (H : W.Has P n u b) (h : P.S.at n ∉ G.C.1) :
    Has W.1 P.t P.gid (P.number n) (P.S.at n) u b ∧ Can O.rel (answer D P.a key m W.1) (v, W'.1) := by
  have c := c.send
  rw [if_neg h] at c
  exact ⟨by simpa only [World.Has, World.side, if_neg h] using H, c.1⟩
theorem pass {α : Type} {n : ℕ} {w : Fin n → α} {p : Prop} {Q : (Fin n → α) → Prop}
    (h : ((∃ l, some (w l) = none) ∧ p) ∨ ∃ u, ((fun l => some (w l)) = fun l => some (u l)) ∧ Q u) : Q w := by
  obtain ⟨u, e, h⟩ := h.resolve_left fun ⟨⟨_, h⟩, _⟩ => nomatch h
  exact (funext fun l => Option.some.inj (congrFun e l) : w = u) ▸ h
theorem side_C (n) : (O.side P n).C = O.C := by unfold Ora.side; split_ifs <;> rfl
theorem side_H (n) : (O.side P n).H = O.H := by unfold Ora.side; split_ifs <;> rfl

theorem reveals_ends (S : Start key P W) {o} (c : Crewed O key P (reveals D P msg mute).run W o W') :
    (o = none ∧ Stopped O P W W') ∨ ∃ B : Begun O P, o = some (B.asked (O.mu (.of P.a P.t) msg) mute) ∧ Shown B msg mute W W' := by
  obtain ⟨v, T, c₁, c⟩ := Crewed.all c
  obtain ⟨tk, rfl, t₁, t₂⟩ := c₁.commits S.gid (by rw [S.crew])
  have F₁ : Frame P W.1 T.1 (fun _ => False) fun _ => False := by
    rw [t₁]; exact ⟨rfl, rfl, fun h lt => List.getElem?_append_left (S.length ▸ lt), fun _ _ => rfl, by simp, by simp⟩
  rcases c with ⟨⟨l, h⟩, rfl, rfl⟩ | ⟨u, hu, c⟩
  · refine .inl ⟨rfl, F₁, fun n i u r e => ?_, .inl ⟨l, tk l, by simpa using h⟩⟩
    have one (p : Fin G.ρ.T → Bool) : (i, Session.flagged u r) ∉ ((List.finRange _).filter p).flatMap fun n => O.entry P (tk n) n := by
      simp [Ora.entry]
    unfold held at e
    split_ifs at e with k
    · rw [t₂, S.crew] at e; exact one _ (List.mem_of_getElem? e)
    · rw [t₁, List.getElem?_append_right (S.length ▸ le_number k)] at e; exact one _ (List.mem_of_getElem? e)
  obtain ⟨B, hB, rfl⟩ := begun_of (congrFun hu)
  have ent (p : Fin G.ρ.T → Bool) : (((List.finRange _).filter p).flatMap fun n => O.entry P (tk n) n) =
      ((List.finRange _).filter p).map fun n => (P.S.at n, Session.committed (B.committed n)) := by
    simp only [Ora.entry, hB, Option.map_some, Option.toList_some]; exact List.flatMap_pure_eq_map ..
  rw [ent] at t₁ t₂
  have len : T.1.sessions.length = P.first + #P.S.honest := by rw [t₁, List.length_append, List.length_map, length_holders, S.length]
  have H₁ n : T.Has P n (.committed (B.committed n)) (W.books P n) := by
    unfold World.Has World.books World.side
    split_ifs with k
    · rw [t₂, S.crew]; exact ⟨rfl, rfl, getElem?_number_corrupt _ k, rfl⟩
    · rw [t₁]; exact ⟨S.key, S.gid, getElem?_number_holder S.length _ k, rfl⟩
  clear c₁ hu t₁ t₂ ent
  -- Open
  obtain ⟨v, T₂, c₂, c⟩ := Crewed.all c
  obtain ⟨rfl, M₂⟩ := c₂.round (r := fun n => if Room (W.books P n) then some (B.sd n) else none) (x := fun n => if Room (W.books P n) then
      ⟨.opened (B.opened (W.books P n).next n), afterOpen (W.books P n), [], []⟩ else ⟨.gone, (W.books P n).closed ∅, [], []⟩) H₁ fun n =>
    acts_send (fun _ => rfl) fun s H => by
      have := is_open (O.side P n) P.a (keyOf P key n) H (S := P.S) (list := B.list) B.sums ⟨n, rfl, rfl⟩
      rwa [side_C] at this
  have F₂ : Frame P W.1 T₂.1 (fun _ => False) fun _ => False :=
    (F₁.trans M₂.frame).congr (fun _ => by simp only [apply_ite Next.ap, ite_self]; simp) fun _ => by simp only [apply_ite Next.fl, ite_self]; simp
  by_cases room : ∀ n, Room (W.books P n)
  swap
  · obtain ⟨-, rfl, rfl⟩ := c.resolve_right fun ⟨w, h, _⟩ => room fun n => by_contra fun k => by simpa [k] using congrFun h n
    refine .inl ⟨rfl, F₂, fun n i u r e => ?_, .inr ⟨not_forall.1 room, M₂.length.trans len, fun n => (M₂.has n).books.trans ?_⟩⟩
    · rw [(M₂.has n).held] at e; split_ifs at e <;> cases e
    · split_ifs <;> rfl
  have H₂ n : T₂.Has P n (.opened (B.opened (W.books P n).next n)) (afterOpen (W.books P n)) := by simpa only [if_pos (room n)] using M₂.has n
  simp only [if_pos (room _)] at c
  -- Refine
  replace c := (pass c).read (.each fun j => (Reads.placed _ _ j).congr (B.placed _ _ _ _ j))
  obtain ⟨v, T₃, c₃, c⟩ := Crewed.all c
  obtain ⟨rfl, M₃⟩ := c₃.round (r := fun n => some fun j => (B.kept n j).map (·.1))
      (x := fun n => ⟨.refined (B.refined (W.books P n).next n), afterOpen (W.books P n), [], []⟩) H₂ fun n =>
    acts_send (fun _ => rfl) fun s H => by
      have := is_refine (O.side P n) P.a (keyOf P key n) H (sds := B.sd) (lows := B.p) B.es (by unfold Ora.lows; rw [side_C]; exact B.lows)
      unfold Ora.kept at this
      rwa [side_C] at this
  -- Reveal
  replace c := pass c
  obtain ⟨v, T₄, c₄, c⟩ := Crewed.all c
  have A₄ n : Acts O key P n (send D P n (.reveal (P.number n) msg (B.told mute n))) (.refined (B.refined (W.books P n).next n))
      (afterOpen (W.books P n)) (some (B.sd' n, B.tags (O.mu (.of P.a P.t) msg) mute n))
      ⟨.revealed (B.revealed (W.books P n).next (O.mu (.of P.a P.t) msg) mute n), afterOpen (W.books P n), [msg], []⟩ :=
    acts_send (fun _ => rfl) fun s H => by
      have := is_reveal (O.side P n) P.a (keyOf P key n) H msg (live := B.told mute n) fun j h => by
        unfold Begun.told at h
        split_ifs at h
        · cases h
        · simpa [Begun.refined] using (isSome_every.1 (Option.isSome_map.symm.trans h) n :)
      unfold Ora.mu at this
      rwa [side_C, side_H] at this
  obtain ⟨rfl, M₄⟩ := c₄.round M₃.has A₄
  have R₄ n := c₄.asks M₃.has A₄ (fun n _ _ _ H c h => reveal_reads (c.holder H h).1 (c.holder H h).2) n rfl
  obtain ⟨rfl, rfl⟩ := Crewed.pure (pass c)
  refine .inr ⟨B, rfl, room, M₄.has, ((F₂.trans M₃.frame).trans M₄.frame).congr (fun m => ?_) (by simp),
    M₄.length.trans (M₃.length.trans (M₂.length.trans len)), R₄⟩
  simp only [List.not_mem_nil, and_false, exists_false, or_self, false_or, List.mem_singleton, exists_and_right, and_comm (a := m = msg)]
  exact and_congr_left fun _ => ⟨fun ⟨_, h⟩ => ⟨_, mem_honest.2 h⟩, fun ⟨_, h⟩ => (exists_at_honest h).imp fun _ => And.right⟩

/-- What Sign leaves at the place n. -/
def Begun.signed (B : Begun O P) (key : Key G) (mu : Bytes) (mute skip : Finset (Party G)) (b : Books G.ρ) (n : Fin G.ρ.T) : Next G :=
  let u := B.revealed b.next mu mute n
  if P.S.at n ∈ skip then ⟨.revealed u, afterOpen b, [], []⟩ else
    ⟨.flagged u.toOpened (B.ready mu mute n key), afterOpen b, [], flagsOf (P.S.at n) u (B.ready mu mute n key)⟩
theorem ready_side (h : P.shown = key.shown) (n) (u : Revealed G) (pads) :
    (O.side P n).ready (P.S.at n) P.a.2 (keyOf P key n) u pads = O.ready (P.S.at n) P.a.2 key u pads := by
  unfold Ora.side keyOf
  split_ifs with k
  · unfold Ora.ready; rw [h, ← rest_shown key u.S k]; rfl
  · rfl
theorem signs_ends {B : Begun O P} {mu} {b : Fin G.ρ.T → Books G.ρ} (h : P.shown = key.shown)
    (H : ∀ n, W.Has P n (.revealed (B.revealed (b n).next mu mute n)) (afterOpen (b n))) (tagged : ∀ n, P.S.at n ∉ skip → B.Tagged mu mute n) {v}
    (c : Crewed O key P (signs D P skip (B.asked mu mute)) W v W') :
    (v = fun n => if P.S.at n ∈ skip then none else some fun j => (B.ready mu mute n key j).isSome) ∧
      Moved P W W' fun n => B.signed key mu mute skip (b n) n := by
  refine c.round H fun n => ?_
  unfold Begun.signed
  split_ifs with k
  · exact acts_pure _
  · refine acts_send (fun _ => rfl) fun s H => ?_
    have := is_sign (O.side P n) P.a (keyOf P key n) H (sds := B.sd') (pads := B.p') (by unfold Ora.highs; rw [side_C]; exact B.highs) (tagged n k)
    rwa [ready_side h] at this
theorem mem_flagsOf {i} {u : Revealed G} {r f} : f ∈ flagsOf i u r ↔ ∃ j x, r j = some x ∧ f = (i, u.S, u.vw, j, x.1.input) := by
  simp only [flagsOf, List.mem_filterMap, List.mem_finRange, true_and, Option.map_eq_some_iff, eq_comm (a := f)]
end RimeCapped.Any.Wit
