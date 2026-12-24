import RimeCapped.Witness.Any.Phases
import RimeCapped.Witness.Any.Algebra
import RimeCapped.Proof.Counts.Holds
/-! # How a session up to the responses can end -/
noncomputable section
namespace RimeCapped.Any.Wit
open Classical Finset Function Common Row RimeCapped.Wit
variable {G : Sharing} {α : Type} {D : Draws G} {O : Ora D} {key : Key G} {P : Plan G} {W W' : World G} {msg : Bytes}

variable (O P) in
/-- The digest μ of the message. -/
abbrev muOf (msg : Bytes) : Bytes := O.mu (.of P.a P.t) msg
/-- The session of the signer at the place n after Sign. -/
def Begun.flagged (B : Begun O P) (key : Key G) (mu : Bytes) (b : Books G.ρ) (n : Fin G.ρ.T) : Session G :=
  .flagged (B.revealed b.next mu ∅ n).toOpened (B.ready mu ∅ n key)
variable (key) in
/-- All signers have passed Sign. -/
structure Flagged (B : Begun O P) (msg : Bytes) (W W' : World G) : Prop where
  room : ∀ n, Room (W.books P n)
  length : W'.1.sessions.length = P.first + #P.S.honest
  frame : Frame P W.1 W'.1 (fun m => m = msg ∧ P.S.honest.Nonempty) fun f => ∃ n, P.S.at n ∉ G.C.1 ∧
    f ∈ flagsOf (P.S.at n) (B.revealed (W.books P n).next (muOf O P msg) ∅ n) (B.ready (muOf O P msg) ∅ n key)
  held : ∀ n i u r, held W'.1 W'.2 P.S P.first n = some (i, .flagged u r) → .flagged u r = B.flagged key (muOf O P msg) (W.books P n) n
  read : ∀ n, P.S.at n ∉ G.C.1 → .inl (take 64 (O.H (PK.of P.a P.t).encode) ++ msg) ∈ O.dom ∧
    cell (.view3 (O.C (.view2 B.vw B.sd B.es)) (muOf O P msg) B.live) ∈ O.dom
/-- The label of the masks of the signer at the place n, and its response. -/
def Begun.label (B : Begun O P) (mu : Bytes) (j : Fin G.ρ.K) (n : Fin G.ρ.T) (r : Ready G.ρ × Bytes) : Cell G := .mask (B.last mu ∅ n) j r.2 r.1.c
def Begun.response (B : Begun O P) (key : Key G) (mu : Bytes) (j : Fin G.ρ.K) (n : Fin G.ρ.T) (r : Ready G.ρ × Bytes) : Masked :=
  plain key (P.S.at n) P.S r.1 + (O.side P n).masks (P.S.at n) P.S (O.C (B.label mu j n r))
variable (key) in
/-- All signers have responded on the attempt j, where rd holds what each had flagged. -/
structure Answered (B : Begun O P) (msg : Bytes) (j : Fin G.ρ.K) (rd : Fin G.ρ.T → Ready G.ρ × Bytes) (W W' : World G) : Prop where
  ready : ∀ n, B.ready (muOf O P msg) ∅ n key j = some (rd n)
  may : ∀ n, (afterOpen (W.books P n)).MayAnswer ((W.books P n).next + j % G.ρ.ns)
  has : ∀ n, W'.Has P n (B.flagged key (muOf O P msg) (W.books P n) n)
    ((afterOpen (W.books P n)).answered ((W.books P n).next + j % G.ρ.ns) (rd n).1.I (rd n).1.c)
  read : ∀ n, P.S.at n ∉ G.C.1 → cell (B.label (muOf O P msg) j n (rd n)) ∈ O.dom ∧ ∀ l ∈ P.S.honest.erase (P.S.at n),
    secret (.mask (min (P.S.at n) l) (max (P.S.at n) l) (O.C (B.label (muOf O P msg) j n (rd n)))) ∈ O.dom
theorem plain_side (h : P.shown = key.shown) (n r) : plain (keyOf P key n) (P.S.at n) P.S r = plain key (P.S.at n) P.S r := by
  unfold keyOf; split_ifs with k
  · unfold plain; rw [h, ← answering_shown key P.S k]
  · rfl
theorem gather_ends (S : Start key P W) {pick o} (c : Crewed O key P (gather D P msg pick).run W o W') :
    (o = none ∧ Stopped O P W W') ∨ ∃ B : Begun O P, Flagged key B msg W W' ∧
      let mu := muOf O P msg; let j := pick fun n j => (B.ready mu ∅ n key j).isSome
      ((o = none ∧ ¬ ∃ i ∈ j, ∀ n, (B.ready mu ∅ n key i).isSome ∧ (afterOpen (W.books P n)).MayAnswer ((W.books P n).next + i % G.ρ.ns)) ∨
        ∃ i ∈ j, ∃ rd, Answered key B msg i rd W W' ∧ o = some (B.asked mu ∅, i, fun n => B.response key mu i n (rd n))) := by
  rcases c.obind with ⟨c₁, rfl⟩ | ⟨r, T, c₁, c⟩ <;> rcases reveals_ends S c₁ with ⟨e, st⟩ | ⟨B, e, sh⟩ <;> cases e
  · exact .inl ⟨rfl, st⟩
  obtain ⟨v, T₂, c₂, c⟩ := c.lbind
  obtain ⟨rfl, M₂⟩ := signs_ends (skip := ∅) S.shown sh.has (fun n _ => B.tagged _ n) c₂
  simp only [Begun.signed, notMem_empty, if_false] at M₂ c
  rw [every_some] at c
  replace c := (c.nbind.resolve_left fun h => nomatch h.1).choose_spec
  rw [← Option.some.inj c.1] at c
  have H₂ n : T₂.Has P n (B.flagged key (muOf O P msg) (W.books P n) n) (afterOpen (W.books P n)) := M₂.has n
  have F₂ := (sh.frame.trans M₂.frame).congr (ap' := fun m => m = msg ∧ P.S.honest.Nonempty) (by simp) fun _ => or_iff_right id
  have rd₂ n h : _ ∧ cell (.view3 _ _ B.live) ∈ O.dom := ⟨(sh.read n h).1, by simpa only [Begun.told, notMem_empty, if_false] using (sh.read n h).2.1⟩
  refine .inr ⟨B, ?_⟩
  rcases c.2.nbind with ⟨h, rfl, rfl⟩ | ⟨j, h, c⟩
  · exact ⟨⟨sh.room, M₂.length.trans sh.length, F₂, fun n i u r e => by rw [(H₂ n).held] at e; cases e; rfl, rd₂⟩, .inl ⟨rfl, by simp [h]⟩⟩
  -- Respond
  obtain ⟨v, T₃, c₃, c⟩ := Crewed.all c
  let may n := (afterOpen (W.books P n)).MayAnswer ((W.books P n).next + j % G.ρ.ns)
  let gone n : Next G := ⟨.gone, (afterOpen (W.books P n)).closed (Ico (W.books P n).next ((W.books P n).next + G.ρ.ns)), [], []⟩
  let x n : Next G := (B.ready (muOf O P msg) ∅ n key j).elim (gone n) fun r => if may n then ⟨B.flagged key (muOf O P msg) (W.books P n) n,
    (afterOpen (W.books P n)).answered ((W.books P n).next + j % G.ρ.ns) r.1.I r.1.c, [], []⟩ else gone n
  have A₃ n : Acts O key P n (send D P n (.respond (P.number n) j)) (B.flagged key (muOf O P msg) (W.books P n) n) (afterOpen (W.books P n))
      ((B.ready (muOf O P msg) ∅ n key j).bind fun r => if may n then some (B.response key (muOf O P msg) j n r) else none) (x n) :=
    acts_send (fun _ => rfl) fun s H => by
      rcases e : B.ready (muOf O P msg) ∅ n key j with _ | r <;> simp only [x, e, Option.elim, Option.bind]
      · exact is_unready _ _ _ H e
      · have := is_respond (O.side P n) P.a (keyOf P key n) H e
        rwa [side_C, show (B.revealed (W.books P n).next (muOf O P msg) ∅ n).S = P.S from rfl, plain_side S.shown] at this
  obtain ⟨rfl, M₃⟩ := c₃.round H₂ A₃
  have nil n : (x n).ap = [] ∧ (x n).fl = [] := by
    simp only [x]; cases B.ready (muOf O P msg) ∅ n key j
    · exact ⟨rfl, rfl⟩
    · simp only [Option.elim]; split_ifs <;> exact ⟨rfl, rfl⟩
  have fl : Flagged key B msg W T₃ := by
    refine ⟨sh.room, M₃.length.trans (M₂.length.trans sh.length), (F₂.trans M₃.frame).congr (by simp [nil]) (by simp [nil]), fun n i u r e => ?_, rd₂⟩
    rw [(M₃.has n).held] at e
    simp only [x] at e
    cases k : B.ready (muOf O P msg) ∅ n key j <;> simp only [k, Option.elim] at e
    · cases e
    · split_ifs at e <;> cases e
      rfl
  rcases c with ⟨⟨n, k⟩, rfl, rfl⟩ | ⟨z, hz, c⟩
  · refine ⟨fl, .inl ⟨rfl, fun ⟨i, hi, ok⟩ => ?_⟩⟩
    cases h.symm.trans hi
    obtain ⟨r, e⟩ := Option.isSome_iff_exists.1 (ok n).1
    simp [e, may, (ok n).2] at k
  obtain ⟨rfl, rfl⟩ := Crewed.pure c
  have one n : ∃ r, B.ready (muOf O P msg) ∅ n key j = some r ∧ may n ∧ B.response key (muOf O P msg) j n r = z n := by
    simpa only [Option.bind_eq_some_iff, Option.ite_none_right_eq_some, Option.some.injEq] using congrFun hz n
  choose rd e m z' using one
  refine ⟨fl, .inr ⟨j, h, rd, ⟨e, m, fun n => by simpa only [x, e, Option.elim, if_pos (m n)] using M₃.has n, fun n => ?_⟩, by rw [funext z']⟩⟩
  exact c₃.asks H₂ A₃ (fun n _ _ _ H c h => respond_reads (c.holder H h).1 (e n) (c.holder H h).2) n (by rw [congrFun hz n]; rfl)
/-- The response with no mask, read from the last state. -/
theorem Answered.clear {B : Begun O P} {j rd} (A : Answered key B msg j rd W W') (n) :
    (held W'.1 W'.2 P.S P.first n).bind (clear key j) = some (plain key (P.S.at n) P.S (rd n).1) := by
  rw [(A.has n).held, Option.bind_some, Begun.flagged, Wit.clear, A.ready]; rfl
/-- All hold the values of one live attempt. -/
theorem Answered.lives {B : Begun O P} {j rd} (A : Answered key B msg j rd W W') (h : 1 ≤ G.ρ.T) : ∃ e I r, B.Lives j e I r ∧
    rd = B.set (muOf O P msg) j e I r ∧ G.ρ.admits I (O.ch (muOf O P msg) (B.w j e I r)) := by
  obtain ⟨-, e, I, r, L⟩ := Begun.lives_of_ready (A.ready ⟨0, h⟩)
  exact ⟨e, I, r, L, funext fun n => (L.eq_set (A.ready n)).1, (L.eq_set (A.ready ⟨0, h⟩)).2⟩
theorem may_open {b : Books G.ρ} (ns : 1 ≤ G.ρ.ns) (res : b.res < G.ρ.Q) (j : ℕ) : (afterOpen b).MayAnswer (b.next + j % G.ρ.ns) :=
  ⟨res, mem_union_right _ (mem_Ico.2 ⟨le_self_add, Nat.add_lt_add_left (Nat.mod_lt _ ns) _⟩)⟩
/-- If nothing can fail and all books have room, all respond. -/
theorem gather_steady {k} (St : Steady D k) (F : O.Fits) (S : Start key P W) (room : ∀ n, Room (W.books P n) ∧ (W.books P n).res < G.ρ.Q)
    {pick o} (hp : (pick fun _ _ => true).isSome) (c : Crewed O key P (gather D P msg pick).run W o W') :
    ∃ B : Begun O P, Flagged key B msg W W' ∧ ∃ j ∈ pick fun _ _ => true, ∃ rd, Answered key B msg j rd W W' ∧
      o = some (B.asked (muOf O P msg) ∅, j, fun n => B.response key (muOf O P msg) j n (rd n)) := by
  rcases gather_ends S c with ⟨-, st⟩ | ⟨B, fl, k⟩
  · rcases st.why with ⟨n, tk, h⟩ | ⟨⟨n, h⟩, -⟩
    exacts [absurd h (St.commit F _ _ _ _), absurd (room n).1 h]
  have all n j : (B.ready (muOf O P msg) ∅ n key j).isSome := by
    obtain ⟨e, I, r, -, h⟩ := B.steady St j
    rw [h _ _ _ _ (notMem_empty _)]; rfl
  simp only [all] at k
  obtain ⟨j, hj⟩ := Option.isSome_iff_exists.1 hp
  exact ⟨B, fl, k.resolve_left fun h => h.2 ⟨j, hj, fun n => ⟨trivial, may_open St.room.2.2.2.1 (room n).2 j⟩⟩⟩

/-! ## Whole runs -/
/-- The plan of a session on the true key. -/
def View.plan (v : View G α) (gid : Dig) (S : Signers G) (first : ℕ) : Plan G := ⟨v.a, v.key.shown, image v.a.2 (total v.key), gid, S, first⟩
/-- Both states after the key and the identifier. -/
abbrev Plan.fresh (P : Plan G) : World G := (keyed P.t P.gid, keyed P.t P.gid)
theorem start_fresh (h : P.shown = key.shown) (z : P.first = 0) : Start key P P.fresh := ⟨h, rfl, rfl, z.symm, rfl⟩
theorem books_fresh (n) : P.fresh.books P n = .empty := by unfold World.books World.side; split_ifs <;> rfl
theorem Start.books (S : Start key P W) (n) : W.books P n = if P.S.at n ∈ G.C.1 then .empty else W.1.books (P.S.at n) := by
  unfold World.books World.side; split_ifs
  exacts [by rw [S.crew], rfl]
theorem Ends.run {gid S} {p : Plan G → Crew D α} {v} (e : Ends O (answer D) (run D gid S p) v) : let P := v.plan gid S 0
    Start v.key P P.fresh ∧ Crewed O v.key P (p P) P.fresh v.out.1 (v.state, v.out.2) := by
  have := can_dealt e.2
  rw [image_total] at this
  exact ⟨start_fresh rfl rfl, this⟩
theorem Ends.sessions {gid j l v} (e : Ends O (answer D) (sessions D gid j l) v) : let t := image v.a.2 (total v.key)
    Can O.rel ((turns D (v.a, v.key.shown, v.checks) t gid j l 0).serve (answer D v.a v.key) (keyed t gid)) (v.out, v.state) := by
  have := can_dealt e.2
  rwa [image_total] at this
/-- The first session of a list, and the rest. -/
theorem can_turns {x : Input G} {t gid j S l first s r} (c : Can O.rel ((turns D x t gid j ((S, msg) :: l) first).serve (answer D x.1 key) s) r) :
    let P : Plan G := ⟨x.1, x.2.1, t, gid, S, first⟩
    ∃ o W', Crewed O key P (gather D P msg fun _ => some j).run (s, keyed t gid) o W' ∧
      ∃ out, Can O.rel ((turns D x t gid j l (first + #S.honest)).serve (answer D x.1 key) W'.1) (out, r.2) ∧ r.1 = o.map (·.2.2) :: out := by
  simp only [turns, serve_seq, can_bind] at c
  obtain ⟨u, c₁, w, c₂, e⟩ := c
  cases e
  exact ⟨u.1.1, (u.2, u.1.2), c₁, w.1, c₂, rfl⟩
theorem can_turns_nil {x : Input G} {t gid j first s r} (c : Can O.rel ((turns D x t gid j [] first).serve (answer D x.1 key) s) r) : r = ([], s) := c
theorem Steady.empty {k} (St : Steady D k) (h : 1 ≤ k) : Room (Books.empty : Books G.ρ) ∧ (Books.empty : Books G.ρ).res < G.ρ.Q := by
  obtain ⟨L, -, -, -, -, K, Q, H⟩ := St.room
  exact ⟨⟨(zero_add _).trans_le ((Nat.le_mul_of_pos_left _ h).trans K), H.fewer L (Nat.le_mul_of_pos_left _ h)⟩, h.trans Q⟩
end RimeCapped.Any.Wit
