import MoulinTables.Witness.Two.Engine.Honest.MirrorBook

/-! # A message on own points is the message of `Two/Wire/Game`, with the pads of the rows moved -/
noncomputable section
namespace MoulinTables.Two.Run.Honest.Mirror
open Common Common.KeyOnly Finset Function Classical SeedEngine
open _root_.MoulinTables.Two.Wire _root_.MoulinTables.Two.Wire.Witness _root_.MoulinTables.Two.Wire.Clerk
open MoulinCores (Chal)

/-- Values that sum to zero are sums of signed pads. -/
theorem exists_pads {ι M : Type} [LinearOrder ι] [AddCommGroup M] (S : Finset ι) (a : ι → M) (h : ∑ j ∈ S, a j = 0) :
    ∃ w : Sym2 ι → M, ∀ j ∈ S, a j + ∑ i ∈ S.erase j, signed j i (w s(j, i)) = 0 := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨c, hc⟩
  · exact ⟨0, nofun⟩
  let w : Sym2 ι → M := fun z => ∑ i ∈ S.erase c, if z = s(i, c) then signed i c (-a i) else 0
  have at' (i) (hi : i ∈ S.erase c) : w s(i, c) = signed i c (-a i) :=
    (sum_eq_single_of_mem i hi fun l hl ne => if_neg (by simp [ne.symm, (mem_erase.1 hi).1])).trans (if_pos rfl)
  refine ⟨w, fun j hj => ?_⟩
  by_cases e : j = c
  · subst e
    rw [sum_congr rfl (g := a) fun i hi => ?_, add_sum_erase _ _ hj, h]
    have := Proof.Pad.signed_swap (mem_erase.1 hi).1.symm (signed i j (-a i))
    rw [Proof.Pad.signed_signed] at this
    rw [Sym2.eq_swap, at' i hi]; exact add_neg_eq_zero.1 this
  · rw [sum_eq_single_of_mem c (mem_erase.2 ⟨Ne.symm e, hc⟩) fun i hi ne => ?_, at' j (mem_erase.2 ⟨e, hj⟩), Proof.Pad.signed_signed, add_neg_cancel]
    rw [show w s(j, i) = 0 from sum_eq_zero fun l _ => if_neg (by simp [e, ne]), Proof.Pad.signed_zero]

variable {p : Profile} {R : Rings p} (C' : Finset p.Party) (g₀ g : (z : Wire.Table R) → z.Val) (Y : Cell p → p.Party → R.K) (nm : Name)
/-- What the points of the bits at `C⁺` add to the rows of `j`. -/
def extra (j : p.Party) : Rows R := fun t l => R.ptsK.weight (R.slotK default) (R.panel nm) j *
  (R.ptsK.fill (R.slotK default) C' 0 (Y t) j * R.ptsK.fill (R.slotK default) C' (Named.seeds C' {} (Clerk.hiddenAt g nm) l).2 0 j)
/-- The values of the attempt that no batch makes. -/
def asideAt : Aside R := fun l => ((g (.keys nm) : Keys R) l).2.2
/-- The two families of oracles agree, but for pads of the rows that take up `extra`. -/
structure Near : Prop where
  hash : ∀ z, g₀ (.hash z) = g (.hash z)
  side : asideAt g₀ nm = asideAt g nm
  list : ∀ l, g₀ (.pads (.list l)) = g (.pads (.list l))
  step : ∀ v, g₀ (.pads (.step v)) = g (.pads (.step v))
  commit : ∃ w : Sym2 p.Party → Rows R, (∀ z, (g₀ (.pads (.commit nm)) : Sym2 p.Party → _) z = (g (.pads (.commit nm)) : Sym2 p.Party → _) z + (0, 0, w z)) ∧
    ∀ j ∈ R.panel nm, extra C' g Y nm j + ∑ i ∈ (R.panel nm).erase j, signed j i (w s(j, i)) = 0
variable {C' g₀ g Y nm} {ε : ℝ}
theorem exists_near (hR : R.Ok ε) (hf : #C' = p.f) : ∃ g₀, Near C' g₀ g Y nm := by
  have sum : ∑ j ∈ R.panel nm, extra C' g Y nm j = 0 := funext fun t => funext fun l => by
    have := (hR.roles nm).2.2
    simp only [Finset.sum_apply, extra, Pi.zero_apply]
    simpa using ((Points.shares_fill (hR.slots _).1 Set.univ C' 0 (Y t)).mul (Points.shares_fill (hR.slots _).1 Set.univ C' _ 0)).interpolate
      (Set.subset_univ _) (by omega)
  obtain ⟨w, hw⟩ := exists_pads _ _ sum
  exact ⟨fun
    | .pads (.commit a) => fun z => (g (.pads (.commit a)) : Sym2 p.Party → _) z + (0, 0, w z)
    | z => g z, fun _ => rfl, rfl, fun _ => rfl, fun _ => rfl, w, fun _ => rfl, hw⟩
theorem near_of (a₁ : ∀ z, g₀ (.hash z) = g (.hash z)) (a₂ : ∀ l, g₀ (.pads l) = g (.pads l))
    (a₃ : ∀ l, ((g₀ (.keys nm) : Keys R) l).2.2 = ((g (.keys nm) : Keys R) l).2.2) : Near C' g₀ g 0 nm :=
  ⟨a₁, funext a₃, fun _ => a₂ _, fun _ => a₂ _, 0, fun z => by rw [a₂]; exact (add_zero _).symm, fun j _ => by
    funext t l; simp [extra, Points.fill, signed]⟩

/-- The public values, with zero points. -/
def bare (A : Mat) (chals : List Chal) : Wire.Setting R := ⟨A, {}, fun _ => {}, chals⟩
variable (C' g nm) in
/-- The label names `nm` alone, and the keys that it reads are kept. -/
def Reads (j : p.Party) (m : Mine R) (t : Aside R) : Label p → Prop
  | .commit a => a = nm ∧ t = asideAt g nm
  | .list l => l.coin = nm
  | .step v => v.list.coin = nm ∧ v.steps.sum ≤ 16 ∧ (∀ i < v.steps.sum, attemptAt v i = nm) ∧
      ∀ b, m.keys nm b = Named.bunch ∅ C' {} (Clerk.hiddenAt g nm) nm j b
variable {key : Key} {V : Vault p} {j : p.Party} {m : Mine R} (h : Holds C' key V g j m nm Y) (A : Mat) (chals : List Chal)
include h
theorem seedAt_eq (b) : m.seedAt nm b = Named.seedAt C' {} (Clerk.hiddenAt g nm) j b := by simp only [Mine.seedAt, Named.seedAt, h.seeds.2.2.1]
theorem rho_eq {a b : p.Party} (e : a = b → a = j) (c) : m.rho ∅ (asideAt g nm) nm a b c = Named.rho ∅ C' {} (Clerk.hiddenAt g nm) a b c := by
  simp only [Mine.rho, Named.rho, notMem_empty, or_self, if_false]
  split_ifs with x
  · rw [seedAt_eq h, e x]
  · rfl
theorem bunch_eq (b) : m.bunch ∅ j (asideAt g nm) nm b = Named.bunch ∅ C' {} (Clerk.hiddenAt g nm) nm j b := funext fun l => by
  simp only [Mine.bunch, Named.bunch, rho_eq h (a := l) (b := j) id]
theorem masked_eq (c) : m.masked nm c = Named.masked C' ({} : Named R) ((values key V : Values R).second nm) ((values key V : Values R).gram nm)
    ((values key V : Values R).mask nm) c j := by
  funext i
  simp only [Mine.masked, Named.masked, h.test.1, h.test.2.1, h.test.2.2]
  rfl
theorem response_eq {v : View p} {i : ℕ} (z : attemptAt v i = nm) : m.response j chals v i = (bare (R := R) A chals).response C' v (values key V) i j := by
  funext t
  simp only [Mine.response, Setting.response, Wire.response, z, h.key', bare, Setting.attempt]
  refine sum_congr rfl fun s _ => congrArg _ (sum_congr rfl fun l hl => ?_)
  rw [h.mask.2 l s (mem_filter.1 hl).2.2]
  rfl
omit h in
theorem bunch_at {v : View p} {t} (z : Reads C' g nm j m t (.step v)) {i : ℕ} (hi : i < v.steps.sum) (b) :
    m.keys (attemptAt v i) b = (bare A chals).bunch ∅ C' v (secretsAt g (.step v)) i j b := by
  have ix : ((Fin.ofNat 16 i : Fin 16) : ℕ) = i := Nat.mod_eq_of_lt (hi.trans_le z.2.1)
  simp only [Setting.bunch, secretsAt, ix, z.2.2.1 i hi, z.2.2.2]
  rfl
theorem chain_eq {v : View p} {t} (z : Reads C' g nm j m t (.step v)) {i : Fin 16} (hi : Released v i) :
    m.chain v i = (bare A chals).chain ∅ C' v (secretsAt g (.step v)) i j := by
  refine Prod.ext ?_ (List.map_congr_left fun n hn => bunch_at A chals z ((List.mem_range.1 hn).trans hi.2) false)
  obtain rfl := z.1
  simp only [Mine.chain, Setting.chain, secretsAt, h.coin.2.2]
  rfl
theorem padded_eq (n : Near C' g₀ g Y nm) (y : Pair) {l : Label p} {t} (z : Reads C' g nm j m t l) (c : Toss) :
    (l.gather j fun O => m.term j chals A y l O + ∑ i ∈ (O \ ∅).erase j, signed j i ((g₀ (.pads l) : Sym2 p.Party → l.Msg R) s(j, i))) =
      padded g ∅ C' ⟨bare A chals, values key V, c, fun _ => y⟩ j l := by
  cases l with
  | commit a =>
    obtain ⟨rfl, -⟩ := z
    obtain ⟨w, e, hw⟩ := n.commit
    have s₁ (i) (u : Rows R) : signed j i ((0, 0, u) : (Label.commit a).Msg R) = (0, 0, signed j i u) := by unfold signed; split_ifs <;> simp
    simp only [padded, Label.gather, e, Proof.Pad.signed_add, s₁, sum_add_distrib, Prod.fst_add, Prod.snd_add, Prod.fst_sum, Prod.snd_sum, sum_const_zero, add_zero]
    refine Prod.ext ?_ (Prod.ext ?_ (funext fun t => funext fun l => if_ctx_congr Iff.rfl (fun x => ?_) fun _ => rfl))
    · simp only [Mine.term, Wire.term, h.mask.1]; rfl
    · simp only [Mine.term, Wire.term, h.mask.1]; rfl
    · have := congrFun (congrFun (hw j x.1) t) l
      simp only [sdiff_empty, Pi.add_apply, Mine.term, Wire.term, h.slot, h.bit, h.seeds.1, extra, Pi.zero_apply] at this ⊢
      rw [show R.ptsK.fill (R.slotK default) C' ((values key V : Values R).bit a t) (Y t) j = R.ptsK.fill (R.slotK default) C' ((values key V : Values R).bit a t) 0 j +
        R.ptsK.fill (R.slotK default) C' 0 (Y t) j by simp [Points.fill]]
      have alg (w a b c d e f : R.K) (z : w * (c * d) + f = 0) : w * (a + (b + c) * d) + (e + f) = w * (a + b * d) + e := by linear_combination z
      exact alg _ _ _ _ _ _ _ this
  | list l => simp only [padded, n.list, Mine.term, Wire.term, show l.coin = nm from z, h.coin.1]; rfl
  | step v =>
    simp only [padded, Label.gather, n.step]
    refine Prod.ext (funext fun o => if_ctx_congr Iff.rfl (fun _ => ?_) fun _ => rfl) (funext fun i => if_ctx_congr Iff.rfl (fun e => ?_) fun _ => rfl)
    · obtain rfl := z.1
      simp only [Prod.fst_add, Pi.add_apply, Mine.term, Wire.term, secretsAt, h.coin.1, h.coin.2.1]; rfl
    · have a := z.2.2.1 i e.2
      simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, Mine.term, Wire.term, secretsAt, a, masked_eq h, h.seeds.2.1]; rfl
omit h in
theorem noise_eq (s : m.slot nm = default) (e : Exact C' V j m nm) : m.noise j nm = ({} : Named R).noise C' nm (V.attempts nm).x j := by
  simp only [Mine.noise, Named.noise, Named.share₁, Named.share₂, s, e.1, e.2, Pi.zero_apply, add_zero]
/-- Under code that answers the oracles by `g₀`, the message is a value. -/
theorem via_send (n : Near C' g₀ g Y nm) {X Q : Type} {W : X → Type} {B : Q → Type} {f : (x : X ⊕ Wire.Table R) → Prog Q B (Two W Table.Val x)}
    (hf : ∀ z, f (.inr z) = pure (g₀ z)) (y : Pair) {l : Label p} {t} (z : Reads C' g nm j m t l) (c : Toss) :
    (m.send (Y := W) ∅ j chals t A y l).via f = pure (sentAt g ∅ C' ⟨bare A chals, values key V, c, fun _ => y⟩ j l) := by
  have many {β : Type} {k : ℕ} {c : Fin k → With R X W β} {a : Fin k → β} (hc : ∀ i, (c i).via f = pure (a i)) : (each k c).via f = pure a := by
    induction k with
    | zero => exact congrArg Prog.ret (Subsingleton.elim _ _)
    | succ k ih => rw [each_succ, via_bind, hc, pure_bind, via_bind, ih fun i => hc i.succ, pure_bind, via_pure]; exact congrArg pure (Fin.cons_self_tail a)
  have every {ι β : Type} [Fintype ι] {c : ι → With R X W β} {a : ι → β} (hc : ∀ i, (c i).via f = pure (a i)) : (all c).via f = pure a := by
    rw [all, via_map, many (a := fun n => a ((Fintype.equivFin ι).symm n)) fun n => hc _, map_pure]
    simp only [Equiv.symm_apply_apply]
  have one (x : Wire.Table R) : (look (A := W) x).via f = pure (g₀ x) := (via_call ..).trans (hf x)
  have hash (x : Wire.Hash R) : (look (A := W) (.hash x)).via f = pure (g (.hash x)) := (one _).trans (congrArg pure (n.hash x))
  let J : Job R := ⟨bare A chals, values key V, c, fun _ => y⟩
  have b₁ : (m.bare (Y := W) ∅ j chals t l).via f = pure (bareAt g ∅ C' J j l) := by
    cases l with
    | commit a =>
      obtain ⟨rfl, rfl⟩ := z
      simp only [Mine.bare, bareAt]
      split_ifs
      · let G := garbledAt g ∅ C' {} a j
        rw [via_map, Mine.garble, via_bind, every (a := fun y : (i : Fin 5) × Res p i => G.1 y.1 y.2) fun y => by
          rw [via_map, h.seeds.2.2.2, hash]; rfl, pure_bind, via_bind, every (a := G.2.1) fun d => by rw [via_map, hash]; rfl, pure_bind, via_bind,
          every (a := G.2.2) fun b => by
            rw [via_map, seedAt_eq h, hash, funext fun l => rho_eq h (a := j) (b := l) (fun _ => rfl) b]; rfl, pure_bind]
        rfl
      · rfl
    | list l => rfl
    | step v =>
      rw [Mine.bare, via_map, many (a := (bareAt g ∅ C' J j (.step v)).1) fun i => by
        simp only [bareAt]
        split_ifs with e
        · rw [via_map, bunch_at A chals z e.2, hash, response_eq h A chals (z.2.2.1 i e.2)]; rfl
        · rfl]
      rfl
  have b₂ : (m.streams (Y := W) j t l).via f = pure (streamsAt g ∅ C' J j l) := by
    cases l with
    | commit a =>
      obtain ⟨rfl, rfl⟩ := z
      simp only [Mine.streams, streamsAt]
      split_ifs
      · rw [via_map, every (a := fun y : Cell p × p.Party => rowAt g a j y.1 y.2 (((Clerk.hiddenAt g a).1 j).2.2.2.2.2 y.1)) fun y => hash _]; rfl
      · rfl
    | list l => rfl
    | step v =>
      rw [Mine.streams, via_map, many (a := streamAt g ∅ C' J v j) fun i => by
        simp only [streamAt]
        split_ifs with e
        · rw [chain_eq h A chals z e, hash]; rfl
        · rfl]
      rfl
  rw [Mine.send, via_bind, one, pure_bind, via_bind, b₁, pure_bind, via_bind, b₂, pure_bind, via_pure, padded_eq h A chals n y z c]
  rfl

end MoulinTables.Two.Run.Honest.Mirror
