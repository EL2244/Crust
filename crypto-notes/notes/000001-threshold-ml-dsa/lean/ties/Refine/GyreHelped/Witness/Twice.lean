import Refine.GyreHelped.Witness.Paths
/-! # A signer that answers round 1 twice breaks `Carries`

`gameM` is `game` with one change of the code: round 1 answers and keeps its old state. A forger that asks round 1 twice wins
it with positive chance, while the model's game gives its reduction nothing, so `Carries` fails for that code. The forger holds one fixed signature, which verifies when key generation draws its key, and reads of the second reply only whether it is an answer. The control thus shows that `Carries` sees this change of a reply, and not that the bound of `Unforgeable` fails. -/
noncomputable section
namespace Refine.GyreHelped.Witness
open Aeneas Aeneas.Std Result Rust Classical Finset Function Common _root_.GyreHelped
open gyre_helped
open gyre_helped.wire (Abort)
open List (ofFn)

def stale (x : sign.Signer) (r : Result (core.result.Result (alloc.vec.Vec U8) Abort × sign.Signer)) :
    Result (core.result.Result (alloc.vec.Vec U8) Abort × sign.Signer) := do let y ← r; ok (y.1, x)
def holdersM (O : Oracles) (P : Setting) (p : key.Public) (C : Finset (Fin P.N)) (K : Fin P.N → Fin 284 → F11)
    (key : Fin P.N → Fin P.N → Bytes) : (x : W.Q ⊕ Ask P.N) → State P.N → Pg (Two W.R Ask.Reply x × State P.N)
  | .inr (.round1 j msg b), st =>
    turn O P C st j (fun X => do pure (stale (st.signer j) (@sign.Signer.round1 X (st.signer j) p (← slice? msg) (← slice? b))))
      (do let (id, _) ← read request1 b; pure (id, ← st.logs[placeOf st.logs id]?)) fun (id, r) => do
        let n := placeOf st.logs id
        let (u, tab) ← drawAt st.pairs1 (n, msg)
        pure (during O C j (key j) (firstLink O id msg) (fun a b => ofFn (u a b)) 0 0,
          { st with logs := st.logs.set n { r with msg := update r.msg j (some msg) }, pairs1 := tab })
  | x, st => Host O P p C K key x st
def gameM (O : Oracles) (P₀ : Setting) (B : Forger P₀.N) : W.Prog Prop := do
  let a ← W.matrix; let s ← sample Stock.key
  let P : Setting := { P₀ with a := a, t := image a.2 s }
  let ((C, named), pair, x) ← B.first (a, P.t)
  if P.T ≤ C.card then pure False else do
    let K₀ ← sample (unif (Fin P.N → Fin 284 → F11))
    let K : Fin P.N → Fin 284 → F11 := fun i => if i ∈ C then named i else K₀ i
    let c1 ← sample (unif (Fin (P.T - 1) → Vec 5 Fq))
    let cσ ← sample (unif (Fin P.N → Fin (P.T - 1) → Fin 256 → F11))
    let share : Fin P.N → Layer.KeyShare lock P.N := fun j =>
      (Layer.shamir (modq s.1) c1 j, fun i => Layer.shamir (Layer.sigma lock a.2 s (K i)) (cσ i) j)
    let key : Fin P.N → Fin P.N → Bytes := fun j i => ofFn (pair j i)
    match some? (IsPublic · P), some? fun f : Fin P.N → sign.Signer => ∀ j, ∃ k, ∃ y : HolderKey P, IsHolderKey k y ∧
        y.me = j ∧ y.share = share j ∧ y.K = K j ∧ y.holder = key j ∧ sign.Signer.new k = ok (f j) with
    | none, _ => pure False
    | some _, none => pure True
    | some p, some f => do
      let ((m, sig), st) ← (B.rest x fun j => if j ∈ C then some (share j) else none).serve
        (holdersM O P p C K key) ⟨f, [], fun _ => none, fun _ => none, fun _ => none, fun _ => none, false⟩
      pure (st.failed ∨ ((∃ u v : Slice U8, bytes u.val = m ∧ bytes v.val = sig ∧ mldsa.verify.verify_internal .MlDsa65 p.pk.deref u v = ok true) ∧
        ¬ ∃ r ∈ st.logs, ∀ j ∈ r.S, j ∉ C → r.msg j = some m))

def isOk : Except Abort Bytes → Bool | .ok _ => true | .error _ => false
/-- It asks round 1 twice, and hands in a signature only if the second ask is answered. -/
def twice (m sig : Bytes) : Forger 2 := ⟨Unit, fun _ => pure ((∅, 0), 0, ()), fun _ _ => do
  let _ ← call (R := Two W.R Ask.Reply) (.inr (.handoff 0 0 [0, 1] 0 0))
  let _ ← call (R := Two W.R Ask.Reply) (.inr (.round1 0 [] (request1 (0, []))))
  let b ← call (R := Two W.R Ask.Reply) (.inr (.round1 0 [] (request1 (0, []))))
  pure (m, if isOk b then sig else [])⟩

/-- Holder j holds the attempt at the stage held, and no record of holder 1 is set. -/
def Old (O : Oracles) {P : Setting} (j i : Fin P.N) (id : Name) (st : State P.N) : Prop :=
  (∃ y a, a.id = id ∧ IsSigner O (st.signer j) (⟨y, [], [(a, .held)], 0⟩ : Signer P)) ∧ ∃ r, st.logs = [r] ∧ r.id = id ∧ i ∈ r.S ∧ r.msg i = none
theorem oneM [Wide] {O : Oracles} {P : Setting} {p} {K key} (hp : IsPublic p P) {j i : Fin P.N} (ne : i ≠ j) {id st} (h : Old O j i id st) :
    All (fun r => isOk r.1 = true ∧ Old O j i id r.2) (holdersM O P p ∅ K key (.inr (.round1 j [] (request1 (id, [])))) st) := by
  obtain ⟨⟨y, a, rfl, hx⟩, r, hl, hr, m1, m2⟩ := h
  have pl : placeOf [r] a.id = 0 := hr ▸ placeOf0
  have hm : Small (request1 (a.id, [])) := by simp [Small, request1, Name.bytes_length]
  have e1 : read request1 (request1 (a.id, [])) = some (a.id, []) := read_enc fun _ e => Witness.request1_injective e
  have run : Runs O (fun X => do pure (stale (st.signer j) (@sign.Signer.round1 X (st.signer j) p (← slice? []) (← slice? (request1 (a.id, [])))))) 
      fun O' => ((Signer.round1 O' (⟨y, [], [(a, .held)], 0⟩ : Signer P) [] (request1 (a.id, []))).1, ⟨y, [], [(a, .held)], 0⟩) := fun O' e => by
    obtain ⟨v, h1, h2, h3⟩ := slice?_small hm
    obtain ⟨m, k1, k2, -⟩ := slice?_small (b := []) (by simp [Small])
    have s := (((@signs _ O'.ext O' P p (plays_ext O') hp).2 _ _ (hx.congr e)).2.2.2 v h3).2.1 m
    rw [h2, k2] at s
    obtain ⟨⟨w, z⟩, s1, s2, -⟩ := WP.spec_imp_exists s
    obtain ⟨x, t1, t2⟩ := settle_spec (r := stale (st.signer j) (@sign.Signer.round1 O'.ext (st.signer j) p m v))
      (Q := fun x => x = st.signer j) (by rw [s1]; simp only [stale, bind_tc_ok]; exact (WP.spec_ok _).2 (And.intro s2 rfl))
    exact ⟨_, x, by simp only [h1, k1]; rfl, t1, t2 ▸ hx⟩
  simp only [holdersM]
  refine (turn_all (k := (a.id, r)) (s' := ⟨y, [], [(a, .held)], 0⟩)
    (Q := fun s => ∃ r, s.logs = [r] ∧ r.id = a.id ∧ i ∈ r.S ∧ r.msg i = none) (notMem_empty _) run
    (by simp only [e1, Option.bind_eq_bind, Option.bind_some, hl, pl]; rfl)
    (fun O' => by rw [round1_ok e1 (by rw [place0]; rfl)]; exact ⟨⟨_, rfl⟩, rfl⟩) ?_).mono ?_
  · refine All.then fun ⟨u, tab⟩ => .pure ⟨rfl, { r with msg := update r.msg j (some []) }, ?_, hr, m1, (update_of_ne ne _ _).trans m2⟩
    simp only [hl, pl]; rfl
  · rintro ⟨v, _⟩ ⟨⟨w, rfl⟩, st', x, q1, rfl, hx'⟩
    exact ⟨rfl, ⟨y, a, rfl, by simpa only [update_self] using hx'⟩, q1⟩
theorem Can.of_all {α β : Type} {Q : α → Prop} {p : Pg α} {f : α → Pg β} {b} (h : All Q p) (h' : ∀ a, Q a → Can b (f a)) : Can b (p >>= f) := by
  obtain ⟨a, ha⟩ := (Env.closed.law p).support_nonempty
  exact Can.bind ha (h' a (h a ha))

theorem mutant_wins [Wide] (O : Oracles) (a₀ : Rho × Mat) : ∃ m sig, 0 < W.Pr (gameM O (Witness.least a₀) (twice m sig)) := by
  obtain ⟨k, m, sig, hA, n1, n2, v, sm, ss⟩ := published
  refine ⟨m, sig, ENNReal.toReal_pos ?_ (PMF.apply_ne_top _ _)⟩
  have ea : expand k.rho = Fips204.toMat k.A := by rw [expand, hA]; rfl
  have c : Can True (gameM O (Witness.least a₀) (twice m sig)) := by
    refine Can.bind (a := k.a) ?_ (Can.bind (a := k.s) (.sample ?_) (Can.bind (.pure rfl) ?_))
    · exact Can.bind (f := fun rho => pure (rho, expand rho)) (.sample (PMF.mem_support_uniformOfFintype k.rho)) (.pure (by rw [ea]; rfl))
    · simp only [Stock.key, Bind.bind, Pure.pure, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff]
      rw [Fips204.norm_eq_size, ← Fips204.toVec_eq] at n1 n2
      exact ⟨_, in_box n1, _, in_box n2, rfl⟩
    dsimp only
    rw [if_neg (by rw [card_empty]; omega)]
    refine .some fun K₀ => .some fun c1 => .some fun cσ => ?_
    split
    · rename_i e
      obtain ⟨p, e', -⟩ := some?_exists (Witness.exists_public { Witness.least a₀ with a := k.a, t := image k.a.2 k.s } rfl ⟨k.A, hA, Eq.refl (Fips204.toMat k.A)⟩)
      cases e'.symm.trans e
    · exact .pure rfl
    · rename_i p f hp hf
      have hp := some?_spec hp
      have hf := some?_spec hf
      obtain ⟨u, u1, u2, -⟩ := slice?_small sm
      obtain ⟨w, w1, w2, -⟩ := slice?_small ss
      obtain ⟨r, r1, r2⟩ := WP.spec_imp_exists (Mldsa.verify_internal_spec .MlDsa65 p.pk.deref u w)
      have pk : bytes p.pk.deref.val = k.pk := by
        rw [deref_val, hp.pk, Setting.pk]; show (PK.of k.a (image k.a.2 k.s)).encode = _
        rw [k.image_eq, k.encode_eq]
      rw [pk, u2, w2] at r2
      have hf' : ∀ i, ∃ y : HolderKey { Witness.least a₀ with a := k.a, t := image k.a.2 k.s }, y.me = i ∧ IsSigner O (f i) ⟨y, [], [], 0⟩ := fun i => by
        obtain ⟨k, y, h1, h2, h3, h4, h5, h6⟩ := hf i
        have : f i = ⟨k, alloc.vec.Vec.new _, 0#u64, alloc.vec.Vec.new _⟩ := by simpa [sign.Signer.new, eq_comm] using h6
        exact ⟨y, h2, by rw [this]; exact ⟨h1, rfl, .nil, rfl⟩⟩
      have run : All (fun r => r.1 = (m, sig) ∧ Old O 0 1 0 r.2) (((twice m sig).rest () fun j => none).serve
          (holdersM O { Witness.least a₀ with a := k.a, t := image k.a.2 k.s } p ∅ (fun i => if i ∈ (∅ : Finset (Fin 2)) then (0 : Fin 2 → Fin 284 → F11) i else K₀ i)
            fun j i => ofFn ((0 : Pairs 2 (Fin 32 → Fin 256)) j i)) ⟨f, [], fun _ => none, fun _ => none, fun _ => none, fun _ => none, false⟩) := by
        simp only [twice, serve_seq, serve_call, serve_pure]
        refine (zero (j := 0) (p := p) (key := fun j i => ofFn ((0 : Pairs 2 (Fin 32 → Fin 256)) j i)) (notMem_empty _) hf' (S := [0, 1]) ⟨show ([0, 1] : List (Fin 2)).Nodup by decide, rfl⟩ List.mem_cons_self 0 0 0).bind fun a ha =>
          (oneM hp (i := 1) (show (1 : Fin 2) ≠ 0 by decide) ⟨ha.2.2.2.1, _, ha.2.1, rfl, List.mem_cons_of_mem _ List.mem_cons_self, rfl⟩).bind fun b hb => (oneM hp (show (1 : Fin 2) ≠ 0 by decide) hb.2).bind fun c hc =>
          .pure ⟨by rw [if_pos hc.1], hc.2⟩
      refine Can.of_all run ?_
      rintro ⟨_, st⟩ ⟨rfl, -, ρ, l1, -, l2, l3⟩
      refine .pure (eq_true (.inr ⟨⟨u, w, u2, w2, by rw [r1, r2.2 v]⟩, ?_⟩)).symm
      rintro ⟨ρ', m1, m2⟩
      rw [show st.logs = [ρ] from l1, List.mem_singleton] at m1
      subst m1
      cases l3.symm.trans (m2 1 l2 (notMem_empty _))
  exact (PMF.mem_support_iff _ _).1 c

theorem Leaves.bind' {Q α β : Type} {R : Q → Type} {A : α → Prop} {B : β → Prop} {p : Prog Q R α} {f : α → Prog Q R β} (h : Leaves A p)
    (h' : ∀ a, A a → Leaves B (f a)) : Leaves B (p >>= f) := by
  induction p with
  | ret a => exact h' a h
  | draw l k ih => exact fun b => ih b (h b)
  | ask x k ih => exact fun b => ih b (h b)
theorem Leaves.serve {Q α σ : Type} {R : Q → Type} {A : α → Prop} {p : Prog Q R α} (h : Leaves A p) (g : (x : Q) → σ → Pg (R x × σ)) (s : σ) :
    All (fun r => A r.1) (p.serve g s) := by
  induction p generalizing s with
  | ret a => exact .pure h
  | draw l k ih => exact All.then (p := sample l) fun b => ih b (h b) s
  | ask x k ih => exact All.then (p := g x s) fun r => ih r.1 (h r.1) r.2

theorem shim_refuses [Wide] (O : Oracles) (a₀ : Rho × Mat) (pk : (Rho × Mat) × Vec 6 Fq) (m sig : Bytes) (held) :
    Leaves (fun r => r.2.ct.length ≠ 48) ((toLayer O (Witness.least a₀) (twice m sig)).rest (pk, ∅, 0, ()) held) := by
  have hm : Small (request1 ((0 : Name), [])) := by simp [Small, request1, Name.bytes_length]
  have e1 : read request1 (request1 ((0 : Name), [])) = some (0, []) := read_enc fun _ e => Witness.request1_injective e
  let P : Setting := { Witness.least a₀ with a := pk.1, t := pk.2 }
  let At' (t : Stage) (st : (Fin P.N → Signer P) × List Name) : Prop := ∃ y a, a.id = 0 ∧ st.1 0 = ⟨y, [], [(a, t)], 0⟩
  refine Leaves.bind' (A := fun r => r.1.2 = []) ?_ ?_
  · simp only [twice, serve_seq, serve_call, serve_pure]
    refine Leaves.bind' (A := fun r => At' .held r.2) ?_ fun a ha => Leaves.bind' (A := fun r => At' (.first []) r.2) ?_ fun b hb =>
      Leaves.bind' (A := fun r => isOk r.1 = false) ?_ fun c hc => ?_
    · simp only [shim]
      rw [if_neg (not_not.2 ⟨by decide, rfl, by simp, by simp [Small]⟩)]
      intro _
      refine ⟨⟨0, 0, 0, 0, fun i => ofFn ((0 : Pairs 2 (Fin 32 → Fin 256)) 0 i), fun _ => []⟩, ⟨0, [0, 1], fun k => (((0 : Vec 6 Fq) k).val % 1024 : ℕ), 0⟩, rfl, ?_⟩
      dsimp only
      rw [if_pos (mem_sdiff.2 ⟨List.mem_toFinset.2 List.mem_cons_self, notMem_empty _⟩)]
      rfl
    · obtain ⟨y, x, e, h⟩ := ha
      have pl : (⟨y, [], [(x, .held)], 0⟩ : Signer P).place 0 = 0 := e ▸ place0
      simp only [shim, relay, h]
      rw [if_neg (notMem_empty _), if_neg (not_not.2 ⟨by simp [Small], hm⟩), round1_ok e1 (a := x) (by rw [pl]; rfl)]
      simp only [e1, Option.bind_eq_bind, Option.bind_some, pl]
      intro _
      exact ⟨y, x, e, update_self 0 (⟨y, [], [(x, Stage.first [])], 0⟩ : Signer P) a.2.1⟩
    · obtain ⟨y, x, e, h⟩ := hb
      have pl : (⟨y, [], [(x, .first [])], 0⟩ : Signer P).place 0 = 0 := e ▸ place0
      simp only [shim, relay, h]
      rw [if_neg (notMem_empty _), if_neg (not_not.2 ⟨by simp [Small], hm⟩)]
      simp only [Signer.round1, e1, pl]
      exact rfl
    · show (if _ then _ else _) = _
      rw [hc]; rfl
  · rintro ⟨⟨m', _⟩, _⟩ rfl
    show (Fips204.sigDecode Fips204.ml65 []).1.length ≠ 48
    simp [Fips204.sigDecode, Fips204.part]

theorem model_zero [Wide] (O : Oracles) (a₀ : Rho × Mat) (m sig : Bytes) :
    W.Pr (Layer.game H expand 2 (toLayer O (Witness.least a₀) (twice m sig))) = 0 := by
  have : All (fun a => ¬ a) (Layer.game H expand 2 (toLayer O (Witness.least a₀) (twice m sig))) := by
    refine All.then fun a => All.then fun s => All.bind (Q := fun r => r = ((∅, 0), (a, image a.2 s), ∅, 0, ())) (.pure rfl) ?_
    rintro _ rfl
    dsimp only
    split
    · exact .pure id
    refine All.then fun K₀ => All.then fun c1 => All.then fun cσ => (Leaves.serve (shim_refuses O a₀ _ m sig _) _ _).bind ?_
    rintro ⟨⟨m', σ⟩, st⟩ h
    refine .pure fun c => h ?_
    rw [show σ.ct = _ from c.1.1.2, take, List.length_take, List.length_ofFn]; rfl
  show (Env.closed.law _ True).toReal = 0
  by_contra c
  exact this True ((PMF.mem_support_iff _ _).2 fun e => c (by rw [e]; rfl)) trivial

/-- With a round 1 that keeps its old state, the inequality of Carries is false. -/
theorem twice_breaks [Wide] (O : Oracles) : ¬ ∀ (P₀ : Setting) (B : Forger P₀.N),
    W.Pr (gameM O P₀ B) ≤ W.Pr (Layer.game H expand P₀.T (toLayer O P₀ B)) := fun h => by
  obtain ⟨m, sig, c⟩ := mutant_wins O 0
  exact absurd (c.trans_le (h _ _)) (by rw [show (Witness.least 0).T = 2 from rfl, model_zero]; exact lt_irrefl _)
end Refine.GyreHelped.Witness
