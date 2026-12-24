import MoulinUnaided.Proof.Box.BaseRows
noncomputable section
namespace MoulinUnaided.Box
open Classical Finset Function Shared.Games Common
open Moulin.Proof.Box (Ora X)
variable {G : Setup} (O : Table) (D : Duo G) (n : Noises G)

def Duo.Same (p p' : X (Option (Msg × State G))) : Prop :=
  fixed O p' = (fixed O p).map (Option.map fun o => (o.1, (D.set o.2).plus O n))
variable {O D n} {r : ℕ} {j : Party G} {u : Run G}
theorem same_pure {o o' : Option (Msg × State G)} (h : o' = o.map fun o => (o.1, (D.set o.2).plus O n)) :
    D.Same O n (pure o) (pure o') := by rw [Duo.Same, fixed_pure, fixed_pure, PMF.pure_map, h]
theorem same_none : D.Same O n (pure none) (pure none) := same_pure rfl
theorem same_some {m : Msg} {s s' : State G} (h : (D.set s).plus O n = s') :
    D.Same O n (pure (some (m, s))) (pure (some (m, s'))) := same_pure (by rw [← h]; rfl)
theorem same_msg {m m' : Msg} {s s' : State G} (hm : m' = m) (h : (D.set s).plus O n = s') :
    D.Same O n (pure (some (m, s))) (pure (some (m', s'))) := hm ▸ same_some h
theorem same_test {m : Msg} {s s' : State G} {e e' : Prop} [Decidable e] [Decidable e'] (he : e' ↔ e)
    (h : (D.set s).plus O n = s') :
    D.Same O n (pure (if e then some (m, s) else none)) (pure (if e' then some (m, s') else none)) := by
  by_cases x : e
  · rw [if_pos x, if_pos (he.2 x)]; exact same_some h
  · rw [if_neg x, if_neg (mt he.1 x)]; exact same_none
theorem same_ite {p p' : X (Option (Msg × State G))} {e e' : Prop} [Decidable e] [Decidable e'] (he : e' ↔ e)
    (h : e → D.Same O n p p') : D.Same O n (if e then p else pure none) (if e' then p' else pure none) := by
  by_cases x : e
  · rw [if_pos x, if_pos (he.2 x)]; exact h x
  · rw [if_neg x, if_neg (mt he.1 x)]; exact same_none
theorem same_call (z : Ora) {f f' : z.Ans → X (Option (Msg × State G))} (h : D.Same O n (f (O z)) (f' (O z))) :
    D.Same O n (call z >>= f) (call z >>= f') := h
theorem Duo.Same.tried {p p' : X (Option (Msg × State G))} (h : D.Same O n p p') :
    fixed O ((D.plus O n).tried p') = (fixed O (D.1.s.tried p)).map fun o => (o.1, (D.set o.2).plus O n) := by
  rw [fixed_tried, fixed_tried, h, PMF.map_comp, PMF.map_comp]
  congr 1; funext o; cases o <;> rfl
theorem same_inRun {f f' : Run G → X (Option (Msg × State G))}
    (h : ∀ u, D.1.s.runs[r]? = some u → D.Same O n (f u) (f' u)) :
    fixed O ((D.plus O n).inRun r f') = (fixed O (D.1.s.inRun r f)).map fun o => (o.1, (D.set o.2).plus O n) := by
  refine Duo.Same.tried ?_
  rw [Duo.plus_runs]
  cases hu : D.1.s.runs[r]? with
  | none => exact same_none
  | some u => exact h u hu

theorem Duo.plus_listed (hu : D.1.s.runs[r]? = some u) (j) : listed (D.known O n r u).g ((D.plus O n).held r j).2 =
    listed (D.known O n r u).g (D.1.s.held r j).2 := by
  rw [Duo.plus_held O n hu]
  cases u with
  | batch => exact congrArg (fun x : Held => listed _ x.2) (add_zero _)
  | _ => exact listed_add ..
theorem Duo.plus_moved (hu : D.1.s.runs[r]? = some u) (dq y yq) :
    (D.plus O n).Moved r j u (D.known O n r u).g dq y yq ↔ D.1.s.Moved r j u (D.known O n r u).g dq y yq := by
  simp only [State.Moved, Duo.plus_listed hu]
theorem Duo.onMember_plain {b : PartyRun G} (h : ∀ (K : Known) v u, K.member v u b = b) : D.onMember O n r j b = b := by
  unfold Duo.onMember; split
  · split_ifs
    · exact h ..
    · rfl
  · rfl
theorem Duo.plus_store (L key) : (D.set (D.1.s.store r j L key)).plus O n = (D.plus O n).store r j L key := by
  have := D.plus_echo O n r j ⟨L, .stored key⟩ none
  rw [Duo.onMember_plain fun _ _ _ => rfl] at this
  unfold State.store
  rw [← this]; rfl

def Known.Settled (K : Known) (u : Run G) (y : Ln → Moulin.F) (L : Seen G) : Then G → Prop
  | .rho _ db .. => omegaOf y = K.t.ω ∧ db = L.db ∧ ∃ of ρ x, u = .keygen of ρ x
  | .weights d _ db _ => omegaOf y = K.t.ω ∧ db = L.db ∧ d.v = K.t.d.v
  | .tee _ g .. | .tie g _ => g = K.g
  | .serve .. => True
theorem Known.settled (K : Known) {k : Then G} {y L} (hc : k.Commits K.t K.g u y L) (hh : K.Holds u L) (x x') :
    K.Settled u y (x :: x' :: L) k := by
  rcases hc with ⟨d, dw, pool, a, P, key, rfl, -⟩ | ⟨yq, L', rfl, hk⟩
  · trivial
  · unfold Then.Fits at hk
    split at hk
    · exact ⟨hh, hk, _, _, _, rfl⟩
    · exact hk.2
    · exact ⟨hh.1, hk.2, hk.1 ▸ sub_eq_zero.1 hh.2.1⟩
    · exact hk
    · exact hk.elim
variable {L : Seen G} {y : Ln → Moulin.F} {yq : Listed G} {k : Then G}
theorem after_other (hu : D.1.s.runs[r]? = some u) (hl : ¬ D.1.s.Leads r j) (h : (D.known O n r u).Settled u y L k) :
    D.Same O n (D.1.s.after r j u L y yq k) ((D.plus O n).after r j u L y yq k) := by
  have put (b) := (D.plus_put O n r j b).trans (congrArg _ (Duo.onMember_other O n hl b))
  have echo (b x) := (D.plus_echo O n r j b x).trans (congrArg ((D.plus O n).echo r j · x) (Duo.onMember_other O n hl b))
  cases k with
  | rho dq db tie tee =>
    refine same_call _ (same_call _ ?_)
    rw [h.1]
    exact same_msg (congrArg (Msg.lines _ <| some ·) (Duo.plus_listed hu j)) (put _)
  | tee ρ g dq yq => cases h; exact same_test (by rw [Duo.plus_moved hu]) (Duo.plus_store ..)
  | serve => exact same_some (put _)
  | weights => exact same_call _ (same_some (echo _ _))
  | tie => cases h; exact same_test (Duo.plus_moved hu ..) (echo _ _)
theorem after_lead (meets : Meets) (f : D.Facts O) (hu : D.1.s.runs[r]? = some u) (hl : lead u.parties = some j)
    (h : (D.known O n r u).Settled u y L k) :
    D.Same O n (D.1.s.after r j u L y yq k) ((D.plus O n).after r j u L y yq ((D.known O n r u).then (nth n r) k)) := by
  have put (b) := (D.plus_put O n r j b).trans (congrArg _ (Duo.onMember_lead O n hu hl b))
  have echo (b x) := (D.plus_echo O n r j b x).trans (congrArg ((D.plus O n).echo r j · x) (Duo.onMember_lead O n hu hl b))
  cases k with
  | rho dq db tie tee =>
    obtain ⟨hω, rfl, of, ρ, x, rfl⟩ := h
    obtain ⟨hd, ⟨qm, hq, hT⟩, hb, -⟩ := (f.runs r _ hu).gen of ρ x rfl
    have e := (D.known O n r (.keygen of ρ x)).tee_lines (nth n r) meets hd
      (by rw [show (D.known O n r (.keygen of ρ x)).qm = qm from congrArg (fun o => (o.map (·.1)).getD 0) hq]; exact hT) hb
      L.db tie tee
    refine same_call _ (same_call _ ?_)
    rw [hω]
    refine same_msg ?_ ((put _).trans (congrArg _ ?_))
    · exact congrArg₂ Msg.lines ((congrArg (Lines.sent j _) e).trans (Known.lines_sent ..)) (congrArg _ (Duo.plus_listed hu j))
    · exact congrArg₂ (fun ls σ => PartyRun.mk L (.sums ls σ _)) e.symm (by simp [Known.Shifted])
  | tee ρ g dq yq => cases h; exact same_test (by rw [Duo.plus_moved hu]) (Duo.plus_store ..)
  | serve => exact same_some (put _)
  | weights d dq db tie =>
    obtain ⟨hω, rfl, hd⟩ := h
    have e := (D.known O n r u).tie_lines (nth n r) L.db tie
    rw [← hd] at e
    refine same_call _ ?_
    rw [hω]
    refine same_msg ?_ ((echo _ _).trans (congrArg ((D.plus O n).echo r j · none) ?_))
    · exact congrArg (Msg.lines · none) ((congrArg (Lines.sent j _) e).trans (Known.lines_sent ..))
    · exact congrArg₂ (fun ls σ => PartyRun.mk L (.sums ls σ _)) e.symm (by simp [Known.Shifted])
  | tie => cases h; exact same_test (Duo.plus_moved hu ..) (echo _ _)

theorem Duo.plus_begin (b : PartyRun G) (a : Request G) (tags met) :
    (D.set { D.1.s.put r j b with requests := D.1.s.requests ++ [a], tags := tags, met := met }).plus O n =
      { (D.plus O n).put r j (D.onMember O n r j b) with
        requests := (D.plus O n).requests ++ [D.onWave O n a], tags := tags, met := met } := by
  rw [← Duo.plus_put]
  exact congrArg (fun w => { (D.set (D.1.s.put r j b)).plus O n with requests := w, tags := tags, met := met }) List.map_append
variable {key : StoredShare} {d : Auth Moulin.Fp} {dw : Tn → Fin 768 → Moulin.Fp} {pool : Pool} {ts : Finset Tn} {m : Bytes}
theorem begin_other (hl : ¬ D.1.s.Leads r j) :
    D.Same O n (D.1.s.begin r j u key L d dw pool ts m) ((D.plus O n).begin r j u key L d dw pool ts m) := by
  refine same_ite Iff.rfl fun _ => ?_
  simp only [Duo.Same, fixed_bind, fixed_digest, PMF.pure_bind]
  refine same_some ((Duo.plus_begin ..).trans ?_)
  rw [Duo.onMember_other O n hl, Duo.onWave_other O n hl]; rfl
theorem digit_sent (x : Row (Fin 3) Moulin.Fp) (a v α dw g p) :
    (digitLine (x.put a v α) dw g).sent p = (digitLine x dw g).sent p + Moulin.Proof.elem a := by
  rw [digitLine, Row.line_put x a v α _ _ (sum_thirds a) (add_sub_cancel_right _ _).symm, Line.put_sent]; rfl
theorem begin_lead (hu : D.1.s.runs[r]? = some u) (hl : lead u.parties = some j) :
    D.Same O n (D.1.s.begin r j u key L d dw pool ts m)
      ((D.plus O n).begin r j u key L d dw ((D.known O n r u).pool (nth n r) pool) ts m) := by
  refine same_ite (by simp only [Known.pool, Option.isSome_map, Duo.plus_met]) fun _ => ?_
  simp only [Duo.Same, fixed_bind, fixed_digest, PMF.pure_bind]
  refine same_some ((Duo.plus_begin ..).trans ?_)
  rw [Duo.onMember_lead O n hu hl, Duo.onWave_lead O n hu hl]
  generalize D.known O n r u = K
  have e (i : Tn) (f : Ready → Ready) : (if i ∈ ts then pool.attempts i else none).map f =
      if i ∈ ts then (pool.attempts i).map f else none := by split_ifs <;> rfl
  have e' (i : Tn) (f : Ready → Ready) : (if i ∈ ts then none else pool.attempts i).map f =
      if i ∈ ts then none else (pool.attempts i).map f := by split_ifs <;> rfl
  simp only [Known.member, Known.wave, Known.pool, ← e, e', Option.map_map, Option.map_some, Option.map_none, comp_def,
    Known.ready, digit_sent]
  rfl

def Stage.New : Stage G → Prop | .waiting | .listed .. => True | _ => False
theorem follow_none {s : State G} (h : ¬ (s.place r j).stage.New) : s.follow r j u L = pure none := by
  unfold State.follow; split <;> simp_all [Stage.New]
theorem Known.member_new (K : Known) (v) (u : Run G) (b : PartyRun G) : (K.member v u b).stage.New ↔ b.stage.New := by
  obtain ⟨_, st⟩ := b; cases st <;> rfl
theorem Known.member_of_new (K : Known) (v) (u : Run G) {b : PartyRun G} (h : b.stage.New) : K.member v u b = b := by
  obtain ⟨_, st⟩ := b; cases st <;> first | rfl | exact h.elim
theorem follow_same (f : D.Facts O) (hu : D.1.s.runs[r]? = some u) :
    D.Same O n (D.1.s.follow r j u L) ((D.plus O n).follow r j u L) := by
  by_cases hn : (D.1.s.place r j).stage.New
  swap
  · rw [follow_none hn, follow_none]
    · exact same_none
    · rw [Duo.plus_member]; unfold Duo.onMember; split
      · split_ifs
        · rwa [Known.member_new]
        · exact hn
      · exact hn
  have e : (D.plus O n).place r j = D.1.s.place r j := Duo.onMember_plain fun K v u => K.member_of_new v u hn
  have sh := f.shaped r u hu j
  unfold State.follow
  rw [e]
  split
  · next u _ _ _ l yq l' y yq' d dw a hs =>
    refine same_ite Iff.rfl fun ht => same_call _ ?_
    simp only [PartyRun.Shaped, hs] at sh
    obtain ⟨h, hl⟩ := Option.isSome_iff_exists.1 (f.runs r u hu).lead
    cases u with
    | reshare P key ρ x =>
      rw [f.weights h r P key ρ x l yq l' y yq' _ hu hl (ht h (lead_mem hl))]
      refine same_msg (congrArg Msg.listing (Duo.plus_listed hu j)) ((D.plus_put O n r j _).trans (congrArg _ ?_))
      exact Duo.onMember_plain fun _ _ _ => rfl
    | _ => exact absurd sh.1 (by simp)
  · next hs =>
    simp only [PartyRun.Shaped, hs] at sh
    rw [sh.2.1]
    exact same_test (and_congr_right' (and_congr_right' (Duo.plus_moved hu ..))) (Duo.plus_store ..)
  · exact same_none
end MoulinUnaided.Box
