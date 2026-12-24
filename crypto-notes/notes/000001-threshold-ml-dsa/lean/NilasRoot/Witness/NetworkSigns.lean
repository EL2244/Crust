import NilasRoot.Witness.Network
import NilasRoot.Proof.Families
import NilasRoot.Proof.Bounds
import Nilas.Witness.NetworkSigns
/-! # The network's run under the root -/
noncomputable section
namespace NilasRoot.Network
open Classical Function Common ShortLived.Witness
open Nilas (Params rowParams stock host signing sure_bind sure_mapM)
open Nilas.Network
variable {P : Params} {I : SigScheme Bytes fun _ => Out} {n : ℕ} {Z₀ : Oracles} {α β : Type} {j : Job}
  {Γ : SigScheme (sharedH.sum Z₀).Z (sharedH.sum Z₀).V} {holds : Γ.PK × (nilasLeaf P I n).I → Bytes → Vouched I → Prop}

/-! ## Counts -/
section Counts
variable {o' : (join holds).all.Z ⊕ Move (join holds) → Bool} {o : Nilas.Move P I → Bool} {c₀ c₁ c₂ c₃ : ℕ}
theorem calls_up (e₁ : ∀ z y, (o' (.inl y)).toNat ≤ (o (.point z)).toNat)
    (e₂ : ∀ x, (o' (.inr (.leaf x))).toNat ≤ (o x.1).toNat) (x) : (up (holds := holds) x).Calls o' (1 * (o x).toNat) := by
  rw [one_mul, up]
  split_ifs with h
  · cases x with
    | point z => cases z <;> exact ⟨e₁ _ _, fun _ => trivial⟩
    | _ => cases h
  · exact ⟨e₂ ⟨x, h⟩, fun _ => trivial⟩
theorem calls_rooted [Inhabited Γ.Sig] (e₁ : ∀ z y, (o' (.inl y)).toNat ≤ (o (.point z)).toNat)
    (e₂ : ∀ x, (o' (.inr (.leaf x))).toNat ≤ (o x.1).toNat) (h₀ : ∀ x, (o (.point x)).toNat ≤ c₀)
    (h₁ : ∀ p L i, (o (.offer p L i)).toNat ≤ c₁) (h₂ : ∀ x, ¬ x.isOracle → ¬ x.isOffer → (o x).toNat ≤ c₂)
    (h₃ : ∀ m c, (o' (.inr (.approve m c))).toNat ≤ c₃) (i) : (rooted (holds := holds) j i).Calls o'
      (j.S.length * c₁ + 5 * j.S.length * c₂ + (2 * j.S.length + 9) * c₀ + c₃) := by
  refine ((Prog.Calls.via (calls_up e₁ e₂) (calls_makeKey h₀ h₁ h₂ _ _)).bind
    (b := c₀ + (c₃ + (1 * (3 * j.S.length * c₂ + (j.S.length + 5) * c₀) + 0))) ?_).mono (by ring_nf; omega)
  rintro (_ | ⟨k, c⟩)
  · trivial
  refine .bind ((calls_up e₁ e₂ _).mono (by rw [one_mul]; exact h₀ _)) fun _ => .bind ((Prog.Calls.call _).mono (h₃ ..)) ?_
  rintro (_ | _ | τ)
  iterate 2 trivial
  refine (Prog.Calls.via (calls_up e₁ e₂) (calls_session h₀ h₂ _ _)).bind ?_
  rintro (_ | σ) <;> trivial
end Counts
theorem counted [Inhabited Γ.Sig] (h : j.S.length = P.T) (i) : let A := rooted (holds := holds) j i
    A.Calls Sum.isLeft (2 * P.T + 9) ∧ A.Calls Sum.isRight (6 * P.T + 1) ∧
      A.Calls (Move.toLeaf (Y := join holds) (·.1.isOffer)) P.T ∧ Leaves (·.1.signed.sigs.length ≤ 1) A := by
  refine ⟨(calls_rooted (o := Nilas.Move.isOracle) (c₀ := 1) (c₁ := 0) (c₂ := 0) (c₃ := 0) (fun _ _ => le_rfl)
      (fun _ => Nat.zero_le _) (fun _ => le_rfl) (fun _ _ _ => le_rfl) (fun x a _ => by simp [a]) (fun _ _ => le_rfl) i).mono (by omega),
    (calls_rooted (o := (!·.isOracle)) (c₀ := 0) (c₁ := 1) (c₂ := 1) (c₃ := 1) (fun _ _ => le_rfl) (fun x => by simp [x.2])
      (fun _ => le_rfl) (fun _ _ _ => le_rfl) (fun _ _ _ => Bool.toNat_le _) (fun _ _ => le_rfl) i).mono (by omega),
    (calls_rooted (o := Nilas.Move.isOffer) (c₀ := 0) (c₁ := 1) (c₂ := 0) (c₃ := 0) (fun _ _ => le_rfl) (fun _ => le_rfl)
      (fun _ => le_rfl) (fun _ _ _ => le_rfl) (fun x _ a => by simp [a]) (fun _ _ => le_rfl) i).mono (by omega),
    Nilas.FitsProof.leaves_any _ _ ?_⟩
  rintro (_ | ⟨k, c⟩)
  · exact Nat.zero_le _
  refine Nilas.FitsProof.leaves_any _ _ fun _ => Nilas.FitsProof.leaves_any _ _ ?_
  rintro (_ | _ | τ)
  iterate 2 exact Nat.zero_le _
  refine Nilas.FitsProof.leaves_any _ _ ?_
  rintro (_ | σ)
  exacts [Nat.zero_le _, le_rfl]

/-! ## The composed game under fixed functions -/
variable (O : Nilas.Oracles I.PK P.b) (O₀ : (z : Z₀.Z) → Z₀.V z)
/-- Values for the root's oracles, with the `H` of `O`. -/
def rootSide : (z : (sharedH.sum Z₀).Z) → (sharedH.sum Z₀).V z | .inl y => O (.h y) | .inr z => O₀ z
theorem fixed_leaf (p : Nilas.Code I.PK P.b α) : fixed (spread holds O O₀) (onLeaf (Y := join holds) (p.via place)) = fixed O p := by
  rw [onLeaf, via_via]
  exact fixed_via (fun x => by cases x <;> rfl) p
theorem fixed_root (p : (sharedH.sum Z₀).Code α) : fixed (spread holds O O₀) (onRoot (Y := join holds) p) = fixed (rootSide O O₀) p :=
  fixed_via (fun x => by cases x <;> rfl) p
variable {O O₀} {a : Rho × Mat} {keys : List (I.PK × I.SK)} {d : Desk (join holds)} {ρ : Γ.PK × Γ.SK}
theorem up_answer (x : Nilas.Move P I) (g : Nilas.State P I) :
    fixed (spread holds O O₀) ((up x).serve (join holds).game.answer (d, ρ, (a, keys), g)) =
      (fixed O ((host P I a x g).via (signing P I keys))).bind fun y => .pure (y.1, d, ρ, (a, keys), y.2) := by
  rw [up]
  split_ifs with h
  · cases x with
    | point z =>
      simp only [host, via_map, lift_signing, fixed_map, fixed_call, PMF.pure_bind]
      cases z <;> rfl
    | _ => cases h
  · rw [serve_call, ← fixed_leaf (holds := holds) O O₀]
    simp only [Challenger.answer, desk, serve_map, serve_call, both, onLeaf, via_map, fixed_map, PMF.bind_bind, PMF.pure_bind]
theorem via_up (p : Net P I α) (g : Nilas.State P I) :
    fixed (spread holds O O₀) ((p.via up).serve (join holds).game.answer (d, ρ, (a, keys), g)) =
      (fixed O ((p.serve (host P I a) g).via (signing P I keys))).bind fun y => .pure (y.1, d, ρ, (a, keys), y.2) := by
  induction p using Prog.induction_do generalizing g with
  | hp x => simp only [via_pure, serve_pure, fixed_pure, PMF.pure_bind]
  | hs γ l k ih => simp only [via_bind, via_sample, serve_seq, serve_sample, via_map, fixed_bind, fixed_map, fixed_sample,
      PMF.bind_bind, PMF.pure_bind, ih]
  | hc x k ih =>
    rw [via_bind, show (call x).via up = up x from Common.via_call _ _]
    simp only [via_bind, serve_seq, serve_call, fixed_bind]
    rw [up_answer]
    simp only [PMF.bind_bind, PMF.pure_bind, ih]
variable (O O₀) in
/-- The program can end from the state `s` of the composed game with a result and a state that meet `Φ`. -/
def Can (p : Prog _ (Two (join holds).all.V (join holds).game.R) α) (s : (join holds).game.σ)
    (Φ : α → (join holds).game.σ → Prop) : Prop :=
  ∃ x ∈ (fixed (spread holds O O₀) (p.serve (join holds).game.answer s)).support, Φ x.1 x.2
theorem Can.bind {p : Prog _ (Two (join holds).all.V (join holds).game.R) α} {f : α → Prog _ _ β} {s Φ}
    (h : Can O O₀ p s fun x s' => Can O O₀ (f x) s' Φ) : Can O O₀ (p >>= f) s Φ := by
  obtain ⟨x, hx, y, hy, h⟩ := h
  exact ⟨y, by rw [serve_seq, fixed_bind]; exact (PMF.mem_support_bind_iff ..).2 ⟨x, hx, hy⟩, h⟩
theorem Can.up {p : Net P I α} {g Φ} (h : May O a keys p g fun x g' => Φ x (d, ρ, (a, keys), g')) :
    Can O O₀ (p.via up) (d, ρ, (a, keys), g) Φ := by
  obtain ⟨x, hx, h⟩ := h
  exact ⟨_, by rw [via_up]; exact (PMF.mem_support_bind_iff ..).2 ⟨x, hx, (PMF.mem_support_pure_iff ..).2 rfl⟩, h⟩
theorem Can.approve {m v f τ t Φ} (hh : holds d.input m v) (hv : fixed O (testVouches P I v) = .pure (some f))
    (hm : m = formatted certContext f.bytes)
    (hτ : τ ∈ (fixed (rootSide O O₀) (Γ.sign ρ.2 m)).support)
    (h : Φ (some τ) (⟨d.input, ⟨m, v, f⟩ :: d.passes⟩, ρ, t)) :
    Can O O₀ (call (R := Two (join holds).all.V (join holds).game.R) (.inr (.approve m v))) (d, ρ, t) Φ := by
  refine ⟨(_, _), ?_, h⟩
  have still (p : ((join holds).S.sum (join holds).Z₁).Code (Option Fields)) (s) :
      (p.via fun z => call (R := Below (join holds)) (Sum.inl z)).serve both s = (·, s) <$> onLeaf p := by
    rw [Common.serve_via]
    simp only [serve_call, both]
    refine (serve_still (fun z => onLeaf (Y := join holds) (call z)) p s).trans ?_
    simp only [onLeaf, Common.via_call]
  have test : fixed (spread holds O O₀) (onLeaf (approves (Y := join holds) d.input m v m)) = .pure (some f) := by
    rw [approves, if_pos hh, onLeaf, via_bind, ← onLeaf, sure_bind ((fixed_leaf O O₀ _).trans hv)]
    exact congrArg PMF.pure (if_pos hm)
  rw [← fixed_root (holds := holds)] at hτ
  rw [serve_call]
  simp only [Challenger.answer, desk, Option.elim, serve_seq, still, fixed_map, fixed_bind, test, PMF.pure_bind, serve_map,
    serve_call, both, onRoot, via_map, PMF.bind_bind, if_true]
  exact (PMF.mem_support_bind_iff ..).2 ⟨τ, hτ, (PMF.mem_support_pure_iff ..).2 rfl⟩

/-! ## The approver's and the verifier's tests -/
variable {D : Draws} {k : Nilas.KeyState} {c : Nilas.Certificate I.Sig} {r : ℕ → Nilas.Run I.PK P.b}
  {L : Nilas.Committee I.PK}
theorem vouches_pass (ok : j.Ok P.T keys.length) (hL : L = j.list P.T (keys.map (·.1))) (m : Made j O a D L k c r) :
    ∃ fit, fixed O (testVouches P I ⟨L, c.S, c.rho, c.t1, c.terms, c.vouches⟩) =
      .pure (some ⟨O (.list L), c.rho, c.t1, c.terms, fit⟩) := by
  obtain ⟨h₁, h₂, h₃, -⟩ := ok.list
  rw [← hL] at h₁ h₂ h₃
  have e : Nilas.formatted Nilas.vouchContext (Nilas.Vouch.bytes ⟨O (.list L), c.S, ⟨c.rho, 0, c.t1⟩, c.terms⟩) =
      k.vouchString O a L := by
    rw [m.shape]
    simp only [Nilas.KeyState.vouchString, Nilas.Vouch.bytes, PK.encode_form, PK.of]
  have hS : c.S = k.S := m.signers.1.trans m.S.symm
  rw [testVouches, dif_pos ⟨⟨h₁, by rw [hL]; rfl, m.signers.1 ▸ ok.2.1.1, m.signers.1 ▸ h₂.1, m.signers.1 ▸ h₂.2,
    m.count.trans (m.S ▸ ok.2.1.1)⟩, m.signers.2 ▸ h₃⟩, Nilas.G, sure_bind (fixed_call O _)]
  dsimp only
  rw [e, sure_bind (sure_mapM _ (fun _ => True) _ fun x hx => ?_)]
  · exact ⟨_, congrArg PMF.pure (if_pos (by simp))⟩
  · obtain ⟨key, hk, p⟩ := m.pass x (hS ▸ hx)
    simp only [Option.mem_def.1 hk]
    rw [Nilas.onH, Nilas.fixed_via_hashH]; exact p

theorem served [Inhabited Γ.Sig] (ok : j.Ok P.T n) (hP : 0 < P.cap ∧ 2402 ≤ P.B) (hn : keys.length = n)
    (nd : (keys.map (·.1)).Nodup) (hv : Vouches O keys) (hs : ∀ i ∈ j.S, D.s i ∈ P.share.support ∧ D.y i ∈ P.nonce.support) {x}
    (hx : x = values j a O P.R (j.list P.T (keys.map (·.1))) D) (calm : Quiet j a P.R D x) (Y : (join holds).Ok)
    (hh : ∀ i m c, c.L = j.list P.T i.2.2 → c.S = j.S → c.terms = j.terms → holds i m c)
    {κ : Γ.PK × Γ.SK} (hκ : ∀ m, ∃ τ, some τ ∈ (fixed (rootSide O O₀) (Γ.sign κ.2 m)).support ∧
      fixed (rootSide O O₀) (Γ.verify κ.1 m τ) = .pure True) :
    let i : (join holds).game.I := (κ.1, a, keys.map (·.1))
    Can O O₀ (rooted j i) (⟨i, []⟩, κ, (a, keys), ⟨keys, [], fun _ => none, 0, []⟩) fun o g =>
      True ∈ (fixed (spread holds O O₀) (accepted (Served j κ a keys D x o.2) o.1 g)).support := by
  intro i
  subst hn hx
  refine .bind (.up ((makeKey_may ok hv fun i hi => (hs i hi).1).mono ?_))
  rintro _ g ⟨k, c, r, rfl, m, h⟩
  obtain ⟨fit, hf⟩ := vouches_pass ok rfl m
  generalize hL' : j.list P.T (keys.map (·.1)) = L at m hf calm ⊢
  obtain ⟨τ, hτ, pass⟩ := hκ (certString (O (.list L)) c)
  refine .bind ⟨(O (.list L), _), by
    rw [up_answer]
    simp only [host, via_map, lift_signing, fixed_map, fixed_call, PMF.pure_bind]
    exact (PMF.mem_support_pure_iff ..).2 rfl, ?_⟩
  refine .bind (.approve (hh _ _ _ hL'.symm m.signers.1 m.signers.2) hf rfl hτ
    (.bind (.up ((session_may ok hP (fun i hi => (hs i hi).2) calm m h).mono ?_))))
  rintro _ g' ⟨σ, r', e, rfl, pk, z, hσ, h', f⟩
  refine ⟨_, (PMF.mem_support_pure_iff ..).2 rfl, ?_⟩
  have read : (join holds).read (certString (O (.list L)) c) = some ⟨O (.list L), c.rho, c.t1, c.terms, fit⟩ := Y.parses [] _ _ rfl
  have key : Fields.key ⟨O (.list L), c.rho, c.t1, c.terms, fit⟩ a ⟨a.2, j.now, j.ctx, j.M, [σ]⟩ = PK.of a k.t := by
    have e₁ : c.rho = a.1 := by rw [m.shape]
    have e₂ : c.t1 = high k.t := by rw [m.shape]
    simp only [Fields.key, e₁, e₂, if_true, PK.of]
  have signed : fixed O (testSigned P I a ⟨O (.list L), c.rho, c.t1, c.terms, fit⟩ ⟨a.2, j.now, j.ctx, j.M, [σ]⟩) = .pure True := by
    rw [testSigned, key, sure_bind (sure_mapM _ (fun _ => True) _ fun x hx => by
      rw [List.mem_singleton.1 hx, Nilas.accepts_via, Nilas.fixed_via_hashH]; exact hσ)]
    exact congrArg PMF.pure (eq_true ⟨(congrArg (·.notBefore) m.signers.2).trans_le ok.2.2.1.1,
      ok.2.2.1.2.1.trans_eq (congrArg (·.notAfter) m.signers.2).symm, ok.2.2.2, by simp, by simp⟩)
  have read' := read
  unfold accepted
  dsimp only at read' ⊢
  rw [read', Option.elim_some, sure_bind ((fixed_root O O₀ _).trans pass), sure_bind ((fixed_leaf O O₀ _).trans signed)]
  refine (PMF.mem_support_pure_iff ..).2 (eq_true ⟨trivial, trivial, ⟨by simp [Certified, Root.asked], ?_⟩, ⟨hL'.symm, m.signers.1⟩,
    ⟨σ, rfl, z⟩, ⟨_, read, rfl, m.signers.2, key.trans pk.symm⟩, rfl, rfl, h'.drew fun i hi => (f i hi).1⟩).symm
  rintro ⟨u, hu, -, -, x, hx, p, y, hp, -, hy, few⟩
  obtain rfl := List.mem_singleton.1 hu
  dsimp only at hx hp hy few
  obtain rfl := party_eq nd (h'.keys ▸ hp) (hL' ▸ hy)
  rw [key, m.signers.1, m.signers.2, ← m.S, ← m.terms] at few
  have := List.count_pos_iff.2 (h'.logged (m.signers.1 ▸ hx) (f x (m.signers.1 ▸ hx)).2)
  simp only [Nilas.State.approvals, List.length_singleton, vouchOf] at few this
  omega

theorem run_mem {A : (join holds).game.Adversary α} {win} {κ : Γ.PK × Γ.SK} {ks : Fin n → I.PK × I.SK}
    (hκ : κ ∈ (fixed (rootSide O O₀) Γ.keygen).support) (hk : ∀ i, ks i ∈ (fixed O (Nilas.onH P I I.keygen)).support)
    (h : let i : (join holds).game.I := (κ.1, a, (List.ofFn ks).map (·.1))
      Can O O₀ (A i) (⟨i, []⟩, κ, (a, List.ofFn ks), ⟨List.ofFn ks, [], fun _ => none, 0, []⟩) fun o g =>
        True ∈ (fixed (spread holds O O₀) (win o g)).support) :
    True ∈ (fixed (spread holds O O₀) (run (join holds).game win A)).support := by
  obtain ⟨x, hx, h⟩ := h
  simp only [run, fixed_bind, fixed_pure, PMF.bind_bind, PMF.pure_bind, PMF.mem_support_bind_iff]
  refine ⟨(κ.1, κ), ?_, ((a, _), (a, _), _), ?_, x, hx, h⟩
  · rw [fixed_root, fixed_map]
    exact (PMF.mem_support_bind_iff ..).2 ⟨κ, hκ, (PMF.mem_support_pure_iff ..).2 rfl⟩
  · rw [fixed_leaf]
    simp only [start, fixed_bind, fixed_sample, fixed_pure, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff]
    exact ⟨a, mem_unif _, ks, mem_each _ _ _ hk, rfl⟩

theorem adv_pos {A : (join holds).game.Adversary α} {win}
    (h : ∀ O₀, True ∈ (fixed (spread holds O O₀) (run (join holds).game win A)).support) : 0 < (join holds).game.adv win A := by
  refine ENNReal.toReal_pos ?_ (PMF.apply_ne_top _ _)
  rw [Env.law_random]
  refine mem_lazy _ _ ?_ _ _ (fun _ _ h => by cases h) (h fun z => (Z₀.ν z).support_nonempty.some)
  rintro (y | z | x)
  exacts [mem_unif _, (Z₀.ν z).support_nonempty.some_mem, law_full O _]

theorem signs : Signs := by
  intro w hw T L L₀ n Z₀ j holds ok hL hL' hR hR' hh Y A q N
  have Yok : Y.Ok := (underRoot (rowParams w T) (stock L) n Z₀ (.single (stockSigner Z₀ L₀)) holds (rowsMeet w hw T L).1).1
  refine ⟨⟨Yok, (underStock Z₀ L₀).2, counted ok.2.1.1, ?_, by have := ok.1; omega⟩, fun κ a ids d O hκ hi hs => ?_⟩
  · obtain ⟨-, h₂, h₃, -⟩ := ok.1
    have h₁ : T ≤ 128 := h₂.trans h₃
    show 2 * T + 9 + (2 * L₀ + 4 + (1 + T * (2 * L + 4))) * (6 * T + 1 + 1) + (6 * T + 1 + n + 2) * (20 + 6 * T + (2 * L + 4)) +
      (1 + T) * (12 + (2 * L + 4)) ≤ _
    exact le_trans (b := 2 * 128 + 9 + (2 * 2 ^ 64 + 4 + (1 + 128 * (2 * 2 ^ 64 + 4))) * (6 * 128 + 1 + 1) +
      (6 * 128 + 1 + 128 + 2) * (20 + 6 * 128 + (2 * 2 ^ 64 + 4)) + (1 + 128) * (12 + (2 * 2 ^ 64 + 4))) (by gcongr) (by norm_num)
  intro keys x win calm
  obtain ⟨k₁, k₂⟩ := stock_keys (P := rowParams w T) hL O hi.1
  suffices h : ∀ O₀, True ∈ (fixed (spread holds O O₀) (run Y.game win A)).support from
    ⟨fun O₀ => (PMF.apply_pos_iff ..).2 (h O₀), adv_pos h⟩
  intro O₀
  refine run_mem (a := a) (κ := stockKey (L := L₀) κ) ((PMF.mem_support_bind_iff ..).2 ⟨κ.1, mem_unif _,
    (PMF.mem_support_bind_iff ..).2 ⟨κ.2, hκ, (PMF.mem_support_pure_iff ..).2 rfl⟩⟩) k₁ ?_
  exact served (holds := holds) ok ⟨(rows_room w hw).1, (rows_room w hw).2.1⟩ (List.length_ofFn ..)
    (by rw [List.map_ofFn]; exact List.nodup_ofFn.2 hi.2) k₂ hs rfl calm Yok hh
    (stock_signs (g := rootSide O O₀) (hash := (World.romWith Z₀.ν).hash) (H := Nilas.hashOf O) (fun _ => rfl) κ.1 hκ hR)
theorem needsApproval : NeedsApproval := fun P I n Z₀ Γ _ j => by
  rw [Challenger.adv, Env.Pr, Env.law_random, (PMF.apply_eq_zero_iff ..).2 fun h => lazy_leaves _ (X := Not) ?_ _ _ h trivial]
  · rfl
  refine Nilas.FitsProof.leaves_any _ _ fun y => Nilas.FitsProof.leaves_bind (Q' := (·.1.1.m = [])) _ _ ?_ fun r e => ?_
  · rw [rooted, serve_seq]
    refine Nilas.FitsProof.leaves_any _ _ ?_
    rintro ⟨_ | ⟨k, c⟩, s⟩
    · rfl
    dsimp only
    rw [serve_seq]
    refine Nilas.FitsProof.leaves_any _ _ fun x => ?_
    rw [serve_seq, serve_call]
    simp only [Challenger.answer, desk, Option.elim, approves, if_false]
    rfl
  · unfold accepted
    rw [e, show (join (P := P) (I := I) (n := n) (Γ := Γ) fun _ _ _ => False).read [] = none from dif_neg (by simp [formatted])]
    exact id
theorem testsRoot : TestsRoot := fun P I n L₀ Z₀ holds E o g h => by
  unfold accepted
  rcases (join holds).read o.m with _ | f
  · exact id
  exact Nilas.FitsProof.leaves_bind (Q' := Not) _ _ (Nilas.Plan.leaves_via (empty_fails _ _ _ h) _) fun _ n =>
    Nilas.FitsProof.leaves_any _ _ fun _ x => n x.1
end NilasRoot.Network
