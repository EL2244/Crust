import Refine.Nunatak.Proof.Keygen.Game.Inv
import Refine.Nunatak.Proof.Keygen.Game.Returns
import Refine.Nunatak.Proof.Keygen.Game.Mean
/-! # Each move gives one reply on the code and in the model, and keeps the relation -/
noncomputable section
namespace Refine.Nunatak.Keygen.Game
open Classical Function Aeneas Aeneas.Std Common Rust _root_.Nunatak _root_.Nunatak.Protocol _root_.Nunatak.Engine.Keygen
open Wire (world)

variable {B : Hashes} {Yb : Type} {C : Outside B} {T : Tables B} {F : Str32 → Name → Rec Yb × KRec field} {c : Party}
  {t : Table B} {n : Note} {R : Run field (kem B) (Rec Yb)} {i : Party}
/-- The run after a step of party i that leaves it in the state st, with the phase ph. -/
theorem Match.set (M : Match C T c t n R) (z : i ≠ c) {st : State B} {ph : Phase} {s : ℕ} {sent sent'}
    (a : st.me = i ∧ st.roles = R.roles ∧ Fit st ∧ s = st.stage) (p : PhaseAt (hashesAt C T t i) (seedAt C T t i) st ph)
    (b : ∀ j ≠ c, ∀ r < 2, (sent r j).elim (sent' r j = fun _ => none) (Cast B R.roles r j (sent' r j))) :
    Match C T c { t with phase := update t.phase i ph, sent := sent } { n with stage := update n.stage i s }
      { R with party := update R.party i st, sent := sent' } := by
  refine ⟨M.roles, M.coins, fun j w => ?_, fun j w => ?_, b⟩ <;> by_cases e : j = i
  · subst e; simp only [update_self]; exact a
  · simp only [update_of_ne e]; exact M.self j w
  · subst e; simp only [update_self]; exact p
  · simp only [update_of_ne e]; exact M.phase j w
theorem Match.stop (M : Match C T c t n R) (z : i ≠ c) (k : (R.party i).kept = none) (s : ℕ) :
    Match C T c { t with phase := update t.phase i .stopped } n (R.after i s none) := by
  obtain ⟨a, b, f, e⟩ := M.self i z
  have := M.set z (st := (R.party i).stop) (ph := .stopped) ⟨a, b, f, e⟩ ⟨k, .inl rfl⟩ M.sent
  rwa [update_eq_self] at this
theorem Match.cast (M : Match C T c t n R) {s : ℕ} {out : Outbox field (kem B)} {y : Bytes} (k : s < 2 → Cast B R.roles s i out y) :
    ∀ j ≠ c, ∀ r < 2, (update t.sent s (update (t.sent s) i (some y)) r j).elim
      (update R.sent s (update (R.sent s) i out) r j = fun _ => none) (Cast B R.roles r j (update R.sent s (update (R.sent s) i out) r j)) := by
  intro j w r lo
  by_cases a : r = s
  · subst a
    rw [update_self, update_self]
    by_cases b : j = i
    · subst b
      rw [update_self, update_self]
      exact k lo
    · rw [update_of_ne b, update_of_ne b]; exact M.sent j w _ lo
  · rw [update_of_ne a, update_of_ne a]; exact M.sent j w r lo
theorem set_same {α : Type} {l : List α} {k : ℕ} {a : α} (e : l[k]? = some a) : l.set k a = l := by
  obtain ⟨_, rfl⟩ := List.getElem?_eq_some_iff.1 e
  exact List.set_getElem_self _
theorem Inv.set {w : World B} {N N' : List Note} {rs : Runs B Yb} (h : Inv C T c w N rs) {k : ℕ} {t' n' R'}
    (M : Match C T c t' n' R') (e : N' = N.set k n') : Inv C T c { w with runs := w.runs.set k t' } N' (rs.set k R') := by
  subst e
  refine ⟨by simp [h.1], by simp [h.2.1], fun j t n R a b d => ?_⟩
  by_cases e : k = j
  · subst e
    rw [List.getElem?_set_self'] at a b d
    obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 a
    obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 b
    obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 d
    exact M
  · rw [List.getElem?_set_ne e] at a b d
    exact h.2.2 j t n R a b d
theorem Inv.cases {w : World B} {N : List Note} {rs : Runs B Yb} (h : Inv C T c w N rs) (k : ℕ) :
    w.runs[k]? = none ∧ N[k]? = none ∧ rs[k]? = none ∨
      ∃ t n R, w.runs[k]? = some t ∧ N[k]? = some n ∧ rs[k]? = some R ∧ Match C T c t n R := by
  by_cases l : k < w.runs.length
  · have a := List.getElem?_eq_getElem l
    have b := List.getElem?_eq_getElem (h.1.symm ▸ l : k < N.length)
    have d := List.getElem?_eq_getElem (h.2.1.symm ▸ l : k < rs.length)
    exact .inr ⟨_, _, _, a, b, d, h.2.2 k _ _ _ a b d⟩
  · exact .inl ⟨List.getElem?_eq_none (by omega), List.getElem?_eq_none (by have := h.1; omega),
      List.getElem?_eq_none (by have := h.2.1; omega)⟩
theorem input_short (M : Match C T c t n R) (z : i ≠ c) {s : ℕ} (l9 : s ≤ 9) {bad : Bytes} (l : ¬ 2 ^ 30 ≤ bad.length)
    (honest : Bool) : (inputAt c t i s bad honest).length < 2 ^ 32 - 1 := by
  unfold inputAt
  split
  · simp
  split
  · omega
  have S := M.sent _ (third_ne z).2.1 (s - 1) (by omega)
  rcases g : (if honest then t.sent (s - 1) (third i c) else none) with _ | y
  · simp
  split at g
  · rw [g] at S
    exact input_length _ _ _ (by omega) ((S i (third_ne z).1.symm).1.trans_le (messageLength_le ..))
  · cases g
/-- The relay's reply to the messages out of round s. -/
abbrev joined (i : Party) (s : ℕ) (out : Party → Option (Msg field (kem B) ⊕ Bytes)) : Bytes :=
  if s < 2 then (out (i + 1)).elim [] (·.elim (msgBytes B) id)
  else (List.finRange 3).flatMap fun j => (out j).elim [] (·.elim (msgBytes B) id)
section Reply
variable {cs : Party → (kem B).Coins} {f : Str32} {own : Bytes} {st st' : State (hashes T cs C f)}
  {box out : Outbox field (kem (hashes T cs C f))}
  (e : run (hashes T cs C f) own (st.step noExt expandA box) = some (out, st')) (l : st.stage ≤ 8)
include e l
theorem reply_eq : sealed (hashes T cs C f) st' st.stage out =
    joined st.me st.stage fun j => (out j).map (travelled (B := B) st' st.stage j) := by
  by_cases lo : st.stage < 2
  · obtain ⟨m, x, y, -, k⟩ := sealed_early e l lo (j := st.me + 1) (by generalize st.me = a; revert a; decide)
    refine y.trans (Eq.trans ?_ (if_pos lo).symm)
    refine Eq.trans ?_ (congrArg (fun o => (Option.map (travelled (B := B) st' st.stage (st.me + 1)) o).elim [] _) x).symm
    split at k
    · obtain ⟨g, rfl⟩ : ∃ g, m = .hello g := ⟨_, k⟩
      rfl
    · obtain ⟨g, rfl⟩ : ∃ g, m = .cts g := ⟨_, k⟩
      rfl
  · refine (if_neg lo).trans (Eq.trans (congrArg (List.flatMap · _) (funext fun j => ?_)) (if_neg lo).symm)
    dsimp only
    rcases x : out j with _ | m
    · rfl
    · obtain ⟨hd, b, rfl⟩ := sent_body e l (by omega) x
      exact wire_links hd b
theorem cast_sealed (P : Points B T) (K : Takes B) (lo : st.stage < 2) :
    Cast B st.roles st.stage st.me out (sealed (hashes T cs C f) st' st.stage out) := fun j z => by
  obtain ⟨m, x, y, n, k⟩ := sealed_early e l lo z
  rw [y]
  refine ⟨n, x.trans (congrArg some k), fun s up a la => ?_⟩
  obtain ⟨g, rfl⟩ : ∃ g, m = .hello g := ⟨_, k.trans (if_pos s)⟩
  exact (congrArg (B.encaps · a) (hello_key e s up x (key_length C P _))).trans_ne (K.1 _ a List.length_ofFn la)
end Reply

variable [Fintype Yb] [Nonempty Yb] {h : Coded} (G : ∀ n cs, @Calls (onto B (C.H T n cs)) (C.X T n cs)) (P : Points B T) (K : Takes B)
  (E : Expands B F)
include G P K E
/-- The crate's call on the input of a live party, against the model's step o. -/
theorem step_live_eq (M : Match C T c t n R) (z : i ≠ c) {x} (live : t.phase i = .live x) {bad : Bytes} (l : ¬ 2 ^ 30 ≤ bad.length)
    (honest : Bool) : let s := (R.party i).stage
    let o := stepOf T F c R i (some (broadcast B c R.roles (s - 1) i bad)) honest (senders R.roles (s - 1) i bad)
    ∃ t', step C T c t i x bad honest =
      some (o.map fun o => joined i s fun j => (o.1 j).map (travelled o.2 s j), t') ∧
      Match C T c t' (o.elim n fun _ => { n with stage := update n.stage i (s + 1) }) (R.after i s o) := by
  intro s o
  letI := C.X T (t.fresh i) (t.coins i)
  obtain ⟨me, ρ, fit, -⟩ := M.self i z
  have ph := M.phase i z
  rw [live] at ph
  obtain ⟨X, going⟩ := ph
  obtain ⟨-, xs, l9, kept⟩ := X.place
  have same : _ = o := same_step E M z P K l9 bad honest (Keygen.early (hashesAt C T t i) x (R.party i))
  obtain ⟨y, ey, by'⟩ := slice_of_length (input_short M z l9 l honest)
  rw [← by'] at same
  have ey' : slice (inputAt c t i x.step.val bad honest) = some y := by rw [xs]; exact ey
  have facts : ∀ out st', o = some (out, st') → (∃ box, run (hashesAt C T t i) (seedAt C T t i)
      (PState.step (R.party i) noExt expandA box) = some (out, st') ∧ Stepped (ans T F (R.coins i)) (R.party i) box out st') ∧ Fit st' :=
    fun out st' e => let ⟨box, e⟩ := stepOf_some e; ⟨⟨box, (step_eq E M z box).trans e, stepped _ e⟩, fit_step fit e⟩
  have unfolded : step C T c t i x bad honest = (slice (inputAt c t i x.step.val bad honest)).bind _ := rfl
  rw [unfolded, ey', Option.bind_some]
  by_cases nine : x.step.val = 9
  · have s9 : (R.party i).stage = 9 := xs.symm.trans nine
    obtain ⟨r, er, g⟩ := value_of_spec ((G _ _).finish _ x _ y X)
    rw [if_pos s9] at g
    rw [if_pos nine, er]
    change Gives r (next (hashesAt C T t i) (seedAt C T t i) (R.party i) (Keygen.early (hashesAt C T t i) x (R.party i))
      (bytes y.val)) _ at g
    generalize next (hashesAt C T t i) (seedAt C T t i) (R.party i) _ _ = v at g same
    rcases r with y' | _ <;> rcases v with _ | ⟨out, st'⟩ <;> try exact g.elim
    · obtain ⟨⟨box, -, S⟩, fit'⟩ := facts out st' same.symm
      rw [← same]
      refine ⟨_, congrArg some (Prod.ext (congrArg some ?_) rfl), M.set z ⟨S.same.1.trans me, S.same.2.1.trans ρ, fit', S.stage.1.symm⟩
        ⟨g, .inr (by have := S.stage.1; omega)⟩ fun j w r lo => ?_⟩
      · rw [S.own.2.1 s9]; exact (if_neg (by omega)).symm
      · rw [update_of_ne (by omega)]; exact M.sent j w r lo
    · rw [← same]; exact ⟨_, rfl, M.stop z kept _⟩
  · have s8 : (R.party i).stage ≤ 8 := by omega
    obtain ⟨r, er, g⟩ := value_of_spec ((G _ _).advance _ x _ y X)
    rw [if_neg (show ¬ (R.party i).stage = 9 by omega)] at g
    rw [if_neg nine, er]
    change Gives r (next (hashesAt C T t i) (seedAt C T t i) (R.party i) (Keygen.early (hashesAt C T t i) x (R.party i))
      (bytes y.val)) _ at g
    generalize next (hashesAt C T t i) (seedAt C T t i) (R.party i) _ _ = v at g same
    rcases r with ⟨x', reply⟩ | _ <;> rcases v with _ | ⟨out, st'⟩ <;> try exact g.elim
    · obtain ⟨⟨box, e, S⟩, fit'⟩ := facts out st' same.symm
      rw [← same]
      refine ⟨_, congrArg some (Prod.ext (congrArg some (g.2.trans ((reply_eq e s8).trans (congrArg (joined · _ _) me)))) rfl),
        M.set z ⟨S.same.1.trans me, S.same.2.1.trans ρ, fit', S.stage.1.symm⟩ ⟨g.1, S.same.2.2.2.trans going⟩ ?_⟩
      rw [xs]
      refine M.cast fun lo => ?_
      have := cast_sealed e s8 P K lo
      exact (congrArg₂ (fun ρ j => Cast B ρ s j out _) ρ me).mp (g.2 ▸ this)
    · rw [← same]; exact ⟨_, rfl, M.stop z kept _⟩
theorem matched_deliver (k i bad honest) : Matched h C T F c (Inv C T c) (.deliver k i bad honest) := fun w N rs I => by
  unfold below host relay
  rcases I.cases k with ⟨a, b, -⟩ | ⟨t, n, R, a, b, d, M⟩ <;> simp only [a, b]
  · exact .pure ⟨rfl, I⟩
  by_cases l : 2 ^ 30 ≤ bad.length
  · simp only [l, or_true, if_true]
    split <;> exact .pure ⟨rfl, I⟩
  simp only [l, or_false, if_false, askModel, serve_seq, serve_call]
  by_cases z : i = c
  · rw [host_done d (.inl z)]
    split <;> (try rw [if_pos z]) <;> exact .pure ⟨rfl, I⟩
  have ph := M.phase i z
  rcases live : t.phase i with x | y | _ <;> rw [live] at ph
  swap; · rw [host_done d (.inr ph.2)]; exact .pure ⟨rfl, I⟩
  swap; · rw [host_done d (.inr ph.2)]; exact .pure ⟨rfl, I⟩
  obtain ⟨me, -, fit, s⟩ := M.self i z
  obtain ⟨t', e, M'⟩ := step_live_eq G P K E M z live l honest
  have going : ¬ (R.party i).done := by
    have := ph.1.place.2.2.1
    rintro (k | k)
    · exact absurd (ph.2.symm.trans k) (by simp)
    · exact absurd this (by omega)
  simp only [z, if_false, e, s, M.roles.2, host_deliver E d z me going fit, pure_bind]
  generalize stepOf T F c R i _ honest _ = o at M' ⊢
  rcases o with _ | o
  · exact .pure ⟨rfl, I.set M' (set_same b).symm⟩
  · exact .pure ⟨rfl, I.set M' (congrArg (fun ρ => N.set k ⟨ρ, _⟩) M.roles.2.symm)⟩
omit P K E in
theorem matched_start (ρ) : Matched h C T F c (Inv C T c) (.start ρ) := fun w N rs I => by
  refine .draw _ fun fresh => .draw _ fun coins => .right _ fun key => .ret ⟨rfl, by simp [I.1], by simp [I.2.1], fun k t n R a b d => ?_⟩
  by_cases l : k < w.runs.length
  · rw [List.getElem?_append_left (by first | exact l | simpa [I.1, I.2.1] using l)] at a b d
    exact I.2.2 k t n R a b d
  rw [List.getElem?_append_right (by first | omega | simpa [I.1, I.2.1] using l)] at a b d
  obtain rfl := List.mem_singleton.1 (List.mem_of_getElem? a)
  obtain rfl := List.mem_singleton.1 (List.mem_of_getElem? b)
  obtain rfl := List.mem_singleton.1 (List.mem_of_getElem? d)
  refine ⟨⟨rfl, rfl⟩, rfl, fun i _ => ⟨rfl, rfl, fit_init .., rfl⟩, fun i _ => ?_, fun _ _ _ _ => rfl⟩
  letI := C.X T (fresh i) (coins i)
  obtain ⟨r, e, p⟩ := value_of_spec ((G (fresh i) (coins i)).new ⟨BitVec.ofNat _ i⟩ (rustRoles ρ) zeros 0#u64)
  show PhaseAt _ _ _ ((value _).join.elim .stopped .live)
  rw [e]
  rcases r with _ | x
  · exact absurd ⟨(party_val i).trans_lt i.isLt, ρ, isRoles_rust ρ⟩ p
  obtain ⟨j, σ, a, b, p⟩ := p
  obtain rfl : i = j := Fin.ext ((party_val i).symm.trans a)
  obtain rfl : ρ = σ := Equiv.ext fun r => Fin.ext (by
    have := isRoles_rust ρ
    fin_cases r
    exacts [this.1.symm.trans b.1, this.2.1.symm.trans b.2.1, this.2.2.symm.trans b.2.2])
  exact ⟨(congrArg (fun n => Holds (hashes T (coins i) C (fresh i)) (seedOf T (coins i) C (fresh i)) x (PState.init i ρ n))
    (C.own T (fresh i) (coins i)).1).mp p, rfl⟩
omit G P K E
omit [Fintype Yb] [Nonempty Yb] in
theorem seen_eq {H : Hashes} {y} {st : State H} {sh} (S : IsShare H y st sh) (me : st.me = i) :
    ((bytes y.pk.val, nats y.t0.val, fun p => (nats (y.s1.val[p.val]!).val, nats (y.s2.val[p.val]!).val)) : Seen) =
      ((PK.of sh.key.1 sh.key.2).encode, .ofFn fun j => (modq (low sh.key.2) j).val, fun p => if p = i then ([], [])
        else (.ofFn fun j => ((sh.pieces p).1 j).val, .ofFn fun j => ((sh.pieces p).2 j).val)) := by
  subst me
  have b := S.key.2.2
  unfold Below at b
  rw [S.key.2.1, b]
  simp only [Prod.mk.injEq, true_and]
  funext p
  split
  · obtain ⟨u, v, -⟩ := S.missing
    rw [‹p = st.me›, u, v]; rfl
  · obtain ⟨⟨u, v⟩, -⟩ := S.pieces p ‹_›
    unfold Below at u v
    rw [u, v]
theorem matched_share (k i) : Matched h C T F c (Inv C T c) (.share k i) := fun w N rs I => by
  refine .ret ⟨?_, I⟩
  show (if i = c then none else (w.runs[k]?).bind _) = Option.map _ (if i = c then none else (rs[k]?).bind fun r => (r.party i).kept)
  by_cases z : i = c
  · rw [if_pos z, if_pos z, Option.map_none]
  rw [if_neg z, if_neg z]
  rcases I.cases k with ⟨a, -, d⟩ | ⟨t, n, R, a, -, d, M⟩ <;> rw [a, d]
  · rfl
  have ph := M.phase i z
  rw [Option.bind_some, Option.bind_some]
  rcases live : t.phase i with x | y | _ <;> rw [live] at ph
  · rw [show (R.party i).kept = none from ph.1.place.2.2.2, Option.map_none]
  · obtain ⟨⟨sh, m, S⟩, -⟩ := ph
    rw [show (R.party i).kept = some sh from m, Option.map_some]
    exact congrArg some (seen_eq S (M.self i z).1)
  · rw [show (R.party i).kept = none from ph.1, Option.map_none]
theorem matched_batch (k i p x) : Matched h C T F c (Inv C T c) (.batch k i p x) := fun w N rs I => by
  unfold below host relay modelHost Engine.Keygen.Wire.host Engine.Keygen.host
  simp only [askModel, serve_map, serve_call]
  rcases I.cases k with ⟨a, -, d⟩ | ⟨t, n, R, a, -, d, M⟩ <;> simp only [a, d, Option.bind_none, Option.bind_some, ite_self]
  · exact .ret ⟨rfl, I⟩
  by_cases z : i = c ∨ p = i
  · rw [if_pos z, if_pos (z.imp_right .inl)]
    exact .ret ⟨rfl, I⟩
  obtain ⟨z, z'⟩ := not_or.1 z
  have ph := M.phase i z
  simp only [z, z', false_or, if_false]
  rcases live : t.phase i with y | y | _ <;> rw [live] at ph
  · rw [if_pos (Option.isNone_iff_eq_none.2 ph.1.place.2.2.2)]
    exact .ret ⟨rfl, I⟩
  · obtain ⟨⟨sh, m, S⟩, -⟩ := ph
    have e : read32 (bytes (y.keys.val[p.val]!).val) = (R.party i).keys p := (congrArg read32 (S.keys p)).trans (read32_str32' _)
    rw [if_neg (by rw [show (R.party i).kept = some sh from m]; simp)]
    simp only [e]
    split
    · exact .ret ⟨rfl, (set_same d).symm ▸ I⟩
    · exact .ret ⟨rfl, I⟩
  · rw [if_pos (Option.isNone_iff_eq_none.2 ph.1)]
    exact .ret ⟨rfl, I⟩
/-- **Each move matches.** -/
theorem steps (G : Generates) : Steps := fun W h B C T Yb _ _ F c P K E => by
  have G n cs := (@G W (C.X T n cs) _ (C.runs T n cs P)).2.1
  refine ⟨Inv C T c, ⟨rfl, rfl, fun _ _ _ _ a => nomatch a⟩, fun m => ?_⟩
  cases m with
  | start ρ => exact matched_start G ρ
  | deliver k i bad honest => exact matched_deliver G P K E k i bad honest
  | share k i => exact matched_share k i
  | batch k i p x => exact matched_batch k i p x
  | oracle z => exact fun w N rs I => .ret ⟨rfl, I⟩

end Refine.Nunatak.Keygen.Game
