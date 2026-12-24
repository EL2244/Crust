import Refine.SeedEngineFirm.Proof.Slots.Laws
import Refine.SeedEngine.Proof.Check
/-! # The laws in K, F, the ring over p and the ring over the large prime -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Refine.SeedEngineFirm.Slots
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust seed_engine _root_.SeedEngine Classical
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Check Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
open Refine.SeedEngine.Batch.Check.Proof
open seed_engine.program hiding Ring Unit
open seed_engine.program.firm (Test Last Summed Tallied)
open Finset hiding fold
open Refine.Mldsa (Gives read)
variable {R T : Type} [CommRing R] {C : Field R T} {B : check.Big T}

theorem levels_of (W : Words64) (h : LevelLaws C.toChecks C.good C.el B) (wrap : ∀ v, B.WholeInst.wrap v = ok (C.data v))
    (read : (∀ v, B.WholeInst.of (C.data v) ⦃ r => r.val = v.val ⦄) ∧ B.WholeInst.of .None ⦃ r => r.val = [] ⦄) : Levels C B where
  whole := h.whole
  pack := ⟨h.pack.1, h.pack.2.1, h.pack.2.2.1⟩
  wrap := wrap
  read := read
  pairs x y sums b size hx hy hl _ h8 lx es ls gs := by
    rw [h.pairs]
    exact add_pairs_spec W h.whole x y sums b size hx hy hl h8 (es ▸ (upto_le _ (by omega)).trans_lt lx) ls gs

theorem laws_of {P : Plan} (h : BigLaws C.toChecks C.good C.el B) (l : Levels C B) (hn : ∀ r, C.narrow r ↔ r = C.small)
    (hs : ∀ r, C.shift r = 1) (lower : ∀ w r r', B.lower w r r' = ok w)
    (starred : ∀ s L w u v, B.starred P s L w u v = ok (u, v)) (onQ : C.small = .Residue → ∀ s x, All.Base P → Stands P s x → ∀ L (w : Slice T) all,
      Narrow C P x L → (∀ a ∈ w.val, C.good a) → upto L.count.val C.pack ≤ w.val.length → B.rows P s L w all ⦃ r => Is C.good C.el r
        (∑ i ∈ range L.count.val, rowWeight C.toChecks (L, w.val.map C.el) i *
          (plain C.toChecks x L i + if all then productsAt C.toChecks x.points L i else 0)) ⦄) : Laws C P B := by
  have base : Base P → All.Base P := fun b => ⟨b.terms, fun w hw => (b.nodes w hw).2⟩
  have on : ∀ L : Line, C.narrow L.ring → C.on L = C.toChecks := fun L e => by rw [Field.on, (hn _).1 e]
  have ready : ∀ x g, Ready C P x g → Check.Proof.Ready C.toChecks C.good P x g := fun x g r =>
    ⟨⟨r.fine, r.size, fun e m => let k := r.named e m
      ⟨⟨(k.2.2 _ (by simp)).1, (hn _).1 (k.2.2 _ (by simp)).2.1, (k.2.2 _ (by simp)).2.2.1⟩,
        ⟨(k.2.2 _ (by simp)).1, (hn _).1 (k.2.2 _ (by simp)).2.1, (k.2.2 _ (by simp)).2.2.1⟩, k.1⟩⟩, r.some,
      fun e m => ⟨((r.named e m).2.2 _ (by simp)).2.2.2, ((r.named e m).2.2 _ (by simp)).2.2.2⟩, h.grouping⟩
  have none : ∀ x L, Narrow C P x L → L.form.star = none := fun x L n => by
    by_contra c
    obtain ⟨k, e⟩ := n.form.2.1 c
    exact (h.rings.narrow k).1 (((hn _).1 n.ring).symm.trans e)
  have small : ∀ x L, Narrow C P x L → L.ring ≠ .Residue → Small C.toChecks P x L := fun x L n ne => by
    have e := (hn _).1 n.ring
    exact ⟨e, n.count.2.1, ⟨e ▸ n.form.1, fun w m => n.form.2.2 w (by simp [reads, m])⟩, e ▸ n.wire, e ▸ n.shown ne,
      fun w m => n.form.2.2 w (by simp [reads, m])⟩
  have dots : ∀ (L : Line) d, C.narrow L.ring → DotFits P L.ring d → d.cols.val ≤ C.pack := fun L d n k => by
    have e := (hn _).1 n
    have := k.2.2.1
    rcases k.1 with r | r
    · rw [h.rings.pack.1 (e ▸ r)]; simpa [r] using this
    · rw [h.rings.pack.2 (e ▸ r)]; simpa [r] using this
  exact { l with
    apart := fun r n e => h.rings.ne (((hn _).1 n).symm.trans e)
    unshifted := ⟨h.rings.ne, hs _⟩
    cross := fun s x b st g r => spec_mono (h.cross P s x (base b) st g (ready x g r)) fun v hv =>
      ⟨hv.1, hv.2.1, (forms_self _ _).congr hv.2.2⟩
    fold := fun s x b st g r => h.fold P s x (base b) st g (ready x g r)
    second := fun s x b st g r => h.second P s x (base b) st g (ready x g r)
    lower := fun w r _ g _ => by rw [lower]; exact (spec_ok _).2 ⟨g, by simp [hs]⟩
    rows := fun s x b st L w all n g lw _ => by
      refine spec_mono (if q : C.small = .Residue then onQ q s x (base b) st L w all n g lw else
        h.rows P s x (base b) st L w all (small x L n ((hn _).1 n.ring ▸ q)) g lw) fun r hr => ⟨hr.1, hr.2.trans ?_⟩
      rw [on L n.ring]
      refine sum_congr rfl fun i _ => congrArg _ ?_
      cases all <;> simp [row, productsAt, none x L n, add_comm]
    starred := fun s x b st L w u v n _ _ _ _ => by
      rw [starred]
      simp only [starLefts, starRights, none x L n, spec_ok]
      exact ⟨grows_nil _, grows_nil _, rfl⟩
    joined := fun s x b st L d w u v n ok e tl tr g lw lu lv => by
      obtain ⟨k1, k2, k3, k4⟩ := ok.2.1 d e
      rw [on L n.ring]
      refine h.joined P s x (base b) st L d w u v (small x L n (by rcases k1.1 with r | r <;> simp [r])) e ⟨k1.1, ⟨k1.2.1, dots L d n.ring k1, k3⟩, k1.2.2.2.1, k4, fun a m => ?_⟩
        tl tr g lw lu lv
      rcases List.mem_pair.1 m with rfl | rfl
      exacts [⟨_, ⟨k1.2.2.2.2.1, k1.2.2.2.2.2.1, rfl⟩, k1.2.2.2.2.2.2⟩, ⟨_, ⟨k2.1, k2.2.1, rfl⟩, k2.2.2⟩]
    dots := dots }

theorem levelsK (W : Words64) : Levels fieldK k.K.Insts.Seed_engineCheckBig :=
  levels_of W (lawsK W).toLevelLaws (fun _ => rfl) ⟨fun _ => (spec_ok _).2 (by simp), Batch.Proof.empty_spec _⟩
theorem levelsF (W : Words64) : Levels fieldF fq.F.Insts.Seed_engineCheckBig :=
  levels_of W (lawsF W).toLevelLaws (fun _ => rfl) ⟨fun _ => (spec_ok _).2 (by simp), Batch.Proof.empty_spec _⟩
theorem levelsP (W : Words64) : Levels fieldP fp.P.Insts.Seed_engineCheckBig :=
  levels_of W (lawsP W).toLevelLaws (fun _ => rfl) ⟨fun _ => (spec_ok _).2 (by simp), Batch.Proof.empty_spec _⟩
theorem levelsG (W : Words64) : Levels fieldG large.Six.Insts.Seed_engineCheckBig :=
  levels_of W (Big.levelsLarge W) (fun _ => rfl) ⟨fun _ => (spec_ok _).2 (by simp), Batch.Proof.empty_spec _⟩

theorem weighsK (W : Words64) (P : Plan) : Weighs fieldK P k.K.Insts.Seed_engineCheckSlotsWeighed where
  toLaws := laws_of (lawsK W) (levelsK W) (fun _ => Iff.rfl) (fun _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ _ _ => rfl) nofun
  weight U j s hP hU hj hs := by
    obtain ⟨small, -, -, slot, -⟩ := ((onTerms_holds W P.terms).2.1 hP)
    have hn := hP.2.2.1
    refine spec_bind small fun e he => spec_bind small fun e1 he1 => spec_bind (slot s hs) fun a ha => ?_
    obtain ⟨-, -, -, -, w, -⟩ := ((inE_holds.2 e1 _ he1).2.1 a _ ha)
    refine spec_bind (w P.terms.n.val U j ((degree_of hP).2.trans_le' (by have := hP.2.2.2.2.1; omega)) hU hj (by omega)).2.1 fun b hb => ?_
    exact spec_mono ((inE_holds.2 e _ he).2.1 b _ hb).2.2.2.1 fun r hr => ⟨trivial, hr⟩
theorem weighsF (W : Words64) (P : Plan) : Weighs fieldF P fq.F.Insts.Seed_engineCheckSlotsWeighed where
  toLaws := laws_of (lawsF W) (levelsF W) (fun _ => Iff.rfl) (fun _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ _ _ => rfl)
    fun _ s x b st L w all n g lw => by
      have e : L.ring = checkF.small := n.ring
      exact rowsF W b st ⟨e, n.count.2.1, ⟨e ▸ n.form.1, fun w m => n.form.2.2 w (by simp [reads, m])⟩, e ▸ n.wire, fun u m =>
        let k := n.reply u m; ⟨k.1.1, (show L.ring = .Residue from e) ▸ k.1.vec st.publics k.2.2, k.2.1⟩⟩ w all g lw
  weight U j s hP _ hj hs := by
    obtain ⟨_, _, _, _, _, _, _⟩ := hP
    refine spec_bind (inQ_holds.2.2 U j s (by omega) (by omega)).2.1 fun a ha => ?_
    exact spec_mono (inF_holds.2 _ _ a 0#usize inF_holds.1.1 inF_holds.1.1 ha.1).2.2.2.2.1 fun r hr => ⟨hr.1, hr.2.trans (by rw [ha.2]; rfl)⟩
theorem weighsP (W : Words64) (P : Plan) : Weighs fieldP P fp.P.Insts.Seed_engineCheckSlotsWeighed where
  toLaws := laws_of (lawsP W) (levelsP W) (fun _ => Iff.rfl) (fun _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ _ _ => rfl) nofun
  weight U j s hP _ hj hs := by
    obtain ⟨_, _, _, _, _, _, _⟩ := hP
    refine spec_bind (inS_holds.2.2.2 U j s (by omega) (by omega)).2 fun a ha => ?_
    exact spec_mono (inP26_holds.2 _ _ a 0#usize inP26_holds.1.1 inP26_holds.1.1 ha.1).2.2.2.2.1 fun r hr => ⟨hr.1, hr.2.trans (by rw [ha.2]; rfl)⟩

end Refine.SeedEngineFirm.Slots
