import Sylvanite.Proof.Math.Tokens.Vault
import Sylvanite.Proof.Math.Tokens.Lib
import Sylvanite.Proof.Math.Sampler.Basic
/-! Once the requests do not depend on the nonces, a nonce can be drawn when it is shown. -/
open ENNReal
namespace Sylvanite.Tok.Vault
open Final Final.Model Final.Scheme Client
open Sylvanite.Comp hiding pure

/-! ### `draw` -/

theorem law_length {a} (h : a ∈ law.support) : a.length = 32 := by
  obtain ⟨x, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 h; simp

theorem mem_draw_cons {b l ν} (h : ν ∈ (draw (b :: l)).support) :
    ∃ a ν', ν = a :: ν' ∧ a ∈ (if b then law else PMF.pure zero).support ∧ ν' ∈ (draw l).support := by
  obtain ⟨a, ha, h⟩ := (PMF.mem_support_bind_iff ..).1 h
  obtain ⟨ν', h', rfl⟩ := (PMF.mem_support_map_iff ..).1 h
  exact ⟨a, ν', rfl, ha, h'⟩

theorem draw_length {l ν} (h : ν ∈ (draw l).support) : ν.length = l.length := by
  induction l generalizing ν with
  | nil => rw [(PMF.mem_support_pure_iff ..).1 h]; rfl
  | cons b l ih => obtain ⟨a, ν', rfl, -, h'⟩ := mem_draw_cons h; simp [ih h']

theorem draw_getD {l ν} (h : ν ∈ (draw l).support) (i) : (ν.getD i zero).length = 32 := by
  induction l generalizing ν i with
  | nil => rw [(PMF.mem_support_pure_iff ..).1 h]; rfl
  | cons b l ih =>
    obtain ⟨a, ν', rfl, ha, h'⟩ := mem_draw_cons h
    cases i with
    | zero =>
      cases b
      · rw [(PMF.mem_support_pure_iff ..).1 ha]; rfl
      · exact law_length ha
    | succ i => exact ih h' i

theorem draw_closed {l : List Bool} {i ν} (h : ν ∈ (draw (l.set i false)).support) : ν.set i zero = ν := by
  induction l generalizing ν i with
  | nil => rw [(PMF.mem_support_pure_iff ..).1 h]; rfl
  | cons b l ih =>
    cases i with
    | zero => obtain ⟨a, ν', rfl, ha, -⟩ := mem_draw_cons h; rw [(PMF.mem_support_pure_iff ..).1 ha]; rfl
    | succ i => obtain ⟨a, ν', rfl, -, h'⟩ := mem_draw_cons h; simp [ih h']

theorem draw_append (l l' : List Bool) : draw (l ++ l') = (draw l).bind fun ν => (draw l').map (ν ++ ·) := by
  induction l with
  | nil => simp only [draw, List.nil_append, PMF.pure_bind]; exact (PMF.map_id _).symm
  | cons b l ih => simp [draw, ih, PMF.map_bind, PMF.bind_map, PMF.map_comp, Function.comp_def]

theorem draw_set {l : List Bool} {i} (h : l[i]? = some true) :
    draw l = law.bind fun u => (draw (l.set i false)).map (·.set i u) := by
  induction l generalizing i with
  | nil => simp at h
  | cons b l ih =>
    cases i with
    | zero =>
      obtain rfl : b = true := by simpa using h
      simp [draw, PMF.map_comp, Function.comp_def]
    | succ i =>
      rw [draw, ih (by simpa using h)]
      simp only [List.set_cons_succ, draw, PMF.map_bind, PMF.map_comp, Function.comp_def]
      exact PMF.bind_comm ..

noncomputable def bytesLaw (n : ℕ) : PMF Bytes := (PMF.uniformOfFintype (Fin n → Byte)).map List.ofFn

theorem bytesLaw_add (a b : ℕ) : bytesLaw (a + b) = (bytesLaw a).bind fun x => (bytesLaw b).map (x ++ ·) := by
  rw [bytesLaw, ← Sylvanite.uniform_map_equiv (Fin.appendEquiv a b), Sylvanite.uniform_prod]
  simp [bytesLaw, PMF.map_bind, PMF.bind_map, PMF.map_comp, Function.comp_def, Fin.appendEquiv, List.ofFn_fin_append]

theorem chunks_append {x : Bytes} (h : x.length = 32) (y : Bytes) : chunks (x ++ y) = x :: chunks y := by
  have e : (x ++ y).length / 32 = y.length / 32 + 1 := by rw [List.length_append]; omega
  rw [chunks, e, List.range_succ_eq_map, List.map_cons, List.map_map, chunks]
  congr 1
  · simp [← h]
  · refine List.map_congr_left fun i _ => ?_
    simp only [Function.comp_def]
    rw [show 32 * i.succ = x.length + 32 * i by omega, ← List.drop_drop, List.drop_left]

/-- Random bytes cut into nonces are independent nonces. -/
theorem draw_chunks (m : ℕ) :
    (PMF.uniformOfFintype (Fin (32 * m) → Byte)).map (fun x => chunks (List.ofFn x)) = draw (List.replicate m true) := by
  have : ∀ m, (bytesLaw (32 * m)).map chunks = draw (List.replicate m true) := by
    intro m
    induction m with
    | zero => simp [bytesLaw, draw, PMF.map_comp, Function.comp_def, chunks]; exact PMF.map_const ..
    | succ m ih =>
      rw [show 32 * (m + 1) = 32 + 32 * m by ring, bytesLaw_add, List.replicate_succ, draw, ← ih, PMF.map_bind]
      refine bind_congr_support _ fun x hx => ?_
      simp only [PMF.map_comp, Function.comp_def, chunks_append (law_length hx)]
  rw [← this, bytesLaw, PMF.map_comp]; rfl

/-! ### The lazy vault -/

variable {Q : Type} {R : Q → Type} {Leak : Type} (S : Scheme Q R Leak) {M : Model Q R} {τ A γ : Type}

def put (ν : List Bytes) (o : A × V × τ) : A × V × τ := (o.1, { o.2.1 with ν := ν }, o.2.2)

/-- Running `lz` and then drawing the hidden nonces is drawing them for `l` and then running `E`. -/
def Defers (lz : Comp Q R (A × V × τ)) (l : List Bool) (E : List Bytes → Comp Q R (A × V × τ)) : Prop :=
  ∀ (σ : Type) (g : ∀ q, σ → PMF (R q × σ)) (t : σ),
    (lz.run g t).bind (fun o => (draw o.1.2.1.live).map fun ν => (put ν o.1, o.2)) =
      (draw l).bind fun ν => (E ν).run g t

theorem Defers.keep (c : Comp Q R γ) (F : γ → A × V × τ) {l E} (hF : ∀ x, (F x).2.1.live = l)
    (hE : ∀ ν ∈ (draw l).support, E ν = (fun x => put ν (F x)) <$> c) : Defers (F <$> c) l E := by
  intro σ g t
  rw [bind_congr_support (draw l) (g := fun ν => (c.run g t).map fun o => (put ν (F o.1), o.2))
    fun ν h => by rw [hE ν h, run_map]]
  simp only [run_map, PMF.bind_map, Function.comp_def, hF]
  exact PMF.bind_comm ..

theorem Defers.pure (a : A × V × τ) {l E} (hF : a.2.1.live = l)
    (hE : ∀ ν ∈ (draw l).support, E ν = pure (put ν a)) : Defers (R := R) (pure a) l E :=
  Defers.keep (.pure ()) (fun _ => a) (fun _ => hF) hE

theorem Defers.open {l : List Bool} {i} (h : l[i]? = some true) {lz : Bytes → Comp Q R (A × V × τ)} {E}
    (H : ∀ u, Defers (lz u) (l.set i false) fun ν => E (ν.set i u)) : Defers (coin law >>= lz) l E := by
  intro σ g t
  rw [draw_set h, coin_bind, run_sample, PMF.bind_bind, PMF.bind_bind]
  congr 1; funext u
  rw [H u σ g t, PMF.bind_map]; rfl

noncomputable def lazyParty (lim : ℕ∞) (b : Bool) :
    ∀ q : VQ, V × Refs × S.Clients → Comp Q R (q.Ans Leak × V × Refs × S.Clients)
  | .load full data ref, (v, t) => load (lrBe S true) full data ref v t
  | .alloc m, (v, t) => pure ((), { v with live := v.live ++ List.replicate m true }, t)
  | .start k tag xs, (v, t) => start (lrBe S true) k tag xs { v with ν := [] } t
  | .finish j resp, (v, t) => finish (lrBe S true) true lim j resp v t
  | .reveal i, (v, t) =>
    match v.hidden i with
    | some r => coin law >>= fun u => (fun o => (some o, v.close i, t)) <$> auth S id true v r u
    | none => pure (none, v, t)
  | .pair i i', (v, t) =>
    match v.hidden i, v.hidden i' with
    | some r, some r' => if i ≠ i' ∧ r.Same r' then
        coin law >>= fun u => coin law >>= fun u' => (fun o => (some o, (v.close i).close i', t)) <$> (do
          let o ← auth S id true v (if b then r' else r) u
          let o' ← auth S id true v (if b then r else r') u'
          pure (o, o'))
      else pure (none, v, t)
    | _, _ => pure (none, v, t)

theorem auth_same {v r r'} (h : Rec.Same r r') (u) : auth S id true v r u = auth S id true v r' u := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  simp only [auth, ideal, inpBytes, h1, h2, h3, h4, h5, if_true]

theorem lazy_sym (lim) : lazyParty S lim false = lazyParty S lim true := by
  funext q ⟨v, t⟩
  cases q <;> try rfl
  simp only [lazyParty]
  split
  · rename_i r r' _ _
    refine if_ctx_congr Iff.rfl (fun h => ?_) fun _ => rfl
    simp [auth_same S h.2]
  · rfl

theorem hidden_live {v : V} {i r} (h : v.hidden i = some r) : v.live[i]? = some true := by
  unfold V.hidden at h; split_ifs at h with c; exact c

theorem lr_start (k t) {x₀ x₀' x₁ : List Bytes} (h : x₀.map List.length = x₀'.map List.length) (s) :
    lrBe S true (.start k t (x₀, k, x₁)) s = lrBe S true (.start k t (x₀', k, x₁)) s := by
  simp only [lrBe, Fair, SameLengths, h]; rfl

theorem getD_set {ν : List Bytes} {i u} (h : i < ν.length) : (ν.set i u).getD i zero = u := by
  simp [List.getD_eq_getElem?_getD, h]

theorem defers (lim b) (q : VQ) (v : V) (t) :
    Defers (lazyParty S lim b q (v, t)) v.live fun ν => fnParty S true lim b q ({ v with ν := ν }, t) := by
  cases q with
  | load full data ref =>
    exact .keep _ _ (fun _ => rfl) fun ν _ => rfl
  | alloc m =>
    intro σ g s
    simp [lazyParty, fnParty, eager, draw_append, PMF.map_bind, PMF.map_comp, Function.comp_def, put]
  | start k tag xs =>
    simp only [lazyParty, fnParty, eager, start]
    split
    · split_ifs
      · refine .keep _ _ (fun _ => rfl) fun ν h => ?_
        rw [lr_start S k tag (x₀' := xs.map ({ v with ν := [] } : V).real)]
        · rfl
        · simp only [List.map_map]
          refine List.map_congr_left fun x _ => ?_
          have := draw_getD h x.nonce
          simp [V.real, inpBytes, zero] at this ⊢
          omega
      · exact .pure _ rfl fun _ _ => rfl
    · exact .pure _ rfl fun _ _ => rfl
  | finish j resp =>
    simp only [lazyParty, fnParty, eager, finish]
    split
    · exact .pure _ rfl fun _ _ => rfl
    · split_ifs
      · exact .pure _ rfl fun _ _ => rfl
      · exact .keep _ _ (fun _ => rfl) fun ν _ => rfl
  | reveal i =>
    have e : ∀ ν, V.hidden { v with ν := ν } i = v.hidden i := fun _ => rfl
    simp only [lazyParty, fnParty, eager, e]
    rcases h : v.hidden i with _ | r
    swap
    · refine .open (hidden_live h) fun u => .keep _ _ (fun _ => rfl) fun ν hν => ?_
      have hl := draw_length hν
      have := (List.getElem?_eq_some_iff.1 (hidden_live h)).1
      rw [getD_set (by simpa [hl] using this)]
      simp only [V.close, List.set_set, draw_closed hν]; rfl
    · exact .pure _ rfl fun _ _ => rfl
  | pair i i' =>
    have e : ∀ ν j, V.hidden { v with ν := ν } j = v.hidden j := fun _ _ => rfl
    simp only [lazyParty, fnParty, eager, e]
    rcases h : v.hidden i with _ | r
    · exact .pure _ rfl fun _ _ => rfl
    rcases h' : v.hidden i' with _ | r'
    swap
    · dsimp only
      split_ifs with c hb
      all_goals first | exact .pure _ rfl fun _ _ => rfl | skip
      all_goals
        have l1 := hidden_live h
        have l2 := hidden_live h'
        have n1 := (List.getElem?_eq_some_iff.1 l1).1
        have n2 := (List.getElem?_eq_some_iff.1 l2).1
      · refine .open l2 fun u => .open (i := i) (by rw [List.getElem?_set_ne c.1.symm]; exact l1) fun u' =>
          .keep _ _ (fun _ => List.set_comm _ _ c.1) fun ν hν => ?_
        have hl : ν.length = v.live.length := by simpa using draw_length hν
        have z1 := draw_closed hν
        have z2 := draw_closed (List.set_comm _ _ c.1.symm ▸ hν)
        have g1 : ((ν.set i u').set i' u).getD i' zero = u := getD_set (by simpa [hl] using n2)
        have g2 : ((ν.set i u').set i' u).getD i zero = u' := by
          rw [List.set_comm _ _ c.1]; exact getD_set (by simpa [hl] using n1)
        have g3 : (((ν.set i u').set i' u).set i zero).set i' zero = ν := by
          rw [List.set_comm _ _ c.1, List.set_set, List.set_comm _ _ c.1.symm, List.set_set, z1, z2]
        simp only [g1, g2, V.close, g3, map_def, bind_assoc', pure_def, pure_bind']; rfl
      · refine .open l1 fun u => .open (i := i') (by rw [List.getElem?_set_ne c.1]; exact l2) fun u' =>
          .keep _ _ (fun _ => rfl) fun ν hν => ?_
        have hl : ν.length = v.live.length := by simpa using draw_length hν
        have z1 := draw_closed hν
        have z2 := draw_closed (List.set_comm _ _ c.1 ▸ hν)
        have g1 : ((ν.set i' u').set i u).getD i zero = u := getD_set (by simpa [hl] using n1)
        have g2 : ((ν.set i' u').set i u).getD i' zero = u' := by
          rw [List.set_comm _ _ c.1.symm]; exact getD_set (by simpa [hl] using n2)
        have g3 : (((ν.set i' u').set i u).set i zero).set i' zero = ν := by
          rw [List.set_set, List.set_comm _ _ c.1.symm, List.set_set, z2, z1]
        simp only [g1, g2, V.close, g3, map_def, bind_assoc', pure_def, pure_bind']; rfl
    · exact .pure _ rfl fun _ _ => rfl

theorem lazy_eq (lim b) (Adv : VAdv M Leak Bool) :
    M.run (Prod.fst <$> serve (fnParty S true lim b) Adv ({}, [], {})) =
      M.run (Prod.fst <$> serve (lazyParty S lim b) Adv ({}, [], {})) := by
  simp only [run_def, serve_eq_drive, run_map, run_drive, PMF.map_comp]
  congr 1; funext m
  have := run_kernel (h := exec fun q s => hon (M := M) (lazyParty S lim b q s))
    (h' := exec fun q s => hon (M := M) (fnParty S true lim b q s))
    (fun s => (draw s.1.1.live).map fun ν => (({ s.1.1 with ν := ν }, s.1.2), s.2)) (fun _ => True) (by simp) ?_
    Adv (({}, [], {}), m) trivial
  · have e := congrArg (PMF.map Prod.fst) this
    simp only [draw, PMF.map_bind, PMF.map_comp, PMF.pure_map, PMF.pure_bind, Function.comp_def] at e ⊢
    rw [← e]
    exact congrArg _ (funext fun o => PMF.map_const (draw o.2.1.1.live) o.1)
  · rintro (q | q) ⟨⟨v, t⟩, m⟩ -
    · simp only [exec, PMF.bind_map, PMF.map_comp, Function.comp_def]
      exact PMF.bind_comm ..
    · have := congrArg (PMF.map fun o => (o.1.1, o.1.2, o.2)) (defers S lim b q v t _ (fun q => M.step (.inr q)) m)
      simp only [exec, run_hon, PMF.bind_map, PMF.map_bind, PMF.map_comp, Function.comp_def] at this ⊢
      exact this

theorem hop_sym (M : Model Q R) : HopSym S M := fun lim A => by rw [lazy_eq, lazy_eq, lazy_sym]

end Sylvanite.Tok.Vault
