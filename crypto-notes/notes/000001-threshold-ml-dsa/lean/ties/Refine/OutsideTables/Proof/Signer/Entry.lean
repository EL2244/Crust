import Refine.OutsideTables.Proof.Signer.Start
import Refine.OutsideTables.Proof.List
/-! # Spend, an entry and a message -/
noncomputable section
namespace Refine.OutsideTables.Proof.Sign
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust outside_tables Refine.SeedEngine Refine.SeedEngine.Proof Classical
open outside_tables.profile (Profile)
open outside_tables.forms (Both)
open outside_tables.list (Lasting Attempt Step)
open seed_engine (Abort)
open Common (Bytes)
open Refine.Mldsa (Gives read)
open Refine.SeedEngine.Large (P Fp)
open Refine.Frazil (signed residues chunk Chosen Try must drawn Sized)
open outside_tables.order (Order)
open outside_tables.signer (Signer Approval Held)
open Refine.Frazil (alter)
open ControlFlow

/-- The length of an entry with its answer appended, or a refusal. -/
def Answers (out : alloc.vec.Vec U8) (r : core.result.Result Usize Abort) (out' : alloc.vec.Vec U8) : Except Abort (ℕ × Bytes) → Prop
  | .error e => r = .Err e ∧ out' = out
  | .ok y => (∃ n, r = .Ok n ∧ n.val = y.1) ∧ bytes out'.val = bytes out.val ++ y.2
variable {G : Signer} {m : Memory}
theorem spend_spec (W : Words64) (h : IsMemory G m) (f : FitMemory G.s.record.profile m) (short : Slice U8) (ls : short.val.length = 10) (kind : U8) :
    Signer.spend G short kind ⦃ r G' => if 3 < kind.val then r = .Err .Malformed ∧ G' = G else
      r = .Ok 12#usize ∧ Next G G' (m.spend (bytes short.val) kind.val) ⦄ := by
  unfold Signer.spend
  split
  · exact (spec_ok _).2 ((if_pos (by scalar_tac)).mpr ⟨rfl, rfl⟩)
  have k3 : ¬ 3 < kind.val := by scalar_tac
  simp only [k3, if_false]
  refine spec_bind (sift_loop h f (¬ ·.Names (bytes short.val) kind.val) (signer.names · short kind) fun l o a b =>
    spec_mono (names_spec W a b short ls kind) fun r e => by rw [Bool.eq_iff_iff, e]; simp) fun ⟨s, o, dr, o1, v, v1⟩ ⟨q, h'⟩ => ?_
  have st : v.val = m.stock := h'.stock
  simp only [uncurry_apply_pair]
  refine spec_bind (batch_spec _ short (by omega)) fun x hx => ?_
  unfold Memory.spend
  rw [← show _ = Store.find m.stock _ from st ▸ hx]
  cases x with
  | none => exact (spec_ok _).2 ⟨rfl, q, h'⟩
  | some b =>
  have hb : b.val < v.val.length := (List.findIdx?_eq_some_iff_getElem.1 hx.symm).1
  simp only [Option.map_some, Option.elim_some]
  step as ⟨y, back, ey, eb⟩
  subst ey eb
  refine tail_index short ls fun i hi => ?_
  have next {w : alloc.vec.Vec Held} {k} (e : w.val = k) : Next G ⟨s, o, dr, o1, w, v1⟩
    { m with lists := m.lists.filter (¬ ·.Names (bytes short.val) kind.val), stock := k } := ⟨q, h'.salt, h'.live, e, h'.lists⟩
  have put (y) (e : y = spent kind.val i.val v.val[b.val]) : (v.set b y).val = m.stock.modify b.val (spent kind.val i.val) := by
    rw [e, ← st, List.modify_eq_set_getElem?, List.getElem?_eq_getElem hb]; simp
  split
  · rw [if_pos (by scalar_tac), set_same]
    exact spec_bind (remove_spec v b hb) fun ⟨_, w⟩ ⟨_, e⟩ => (spec_ok _).2 ⟨rfl, next (st ▸ e)⟩
  rw [if_neg (by scalar_tac), ← hi]
  refine spec_bind (free_spec ..) fun c hc => ?_
  have fit := f.stock.2 v.val[b.val] (by rw [← st]; exact List.getElem_mem hb)
  split
  · have lt := free_lt fit (by scalar_tac) (hc.1 ‹_›)
    obtain ⟨c0, c1, c2⟩ := fit.counts
    split
    · have : i.val < v.val[b.val].attempts.val.length := c0 ▸ lt
      step as ⟨_, back, _, eb⟩
      exact next (put _ (by rw [eb, set_alter]; rfl))
    · have : i.val < v.val[b.val].kits.val.length := c1 ▸ lt
      step as ⟨_, back, _, eb⟩
      exact next (put _ (by rw [eb, set_alter]; rfl))
    · rename_i a d
      have : kind.val ≠ 0 ∧ kind.val ≠ 1 := ⟨val_ne a, val_ne d⟩
      have k2 : kind.val = 2 := by scalar_tac
      have : i.val < v.val[b.val].coins.val.length := c2 ▸ k2 ▸ lt
      step as ⟨_, back, _, eb⟩
      exact next (put _ (by rw [eb, set_alter, k2]; rfl))
  · exact (spec_ok _).2 ⟨rfl, next (put _ (spent_same fun d => ‹¬ _› (hc.2 d)).symm)⟩

variable [X : Ext] {aes} (A : Standard X aes)
include A
theorem step_spec {s l o} (hs : FitLasting s) (hl : IsList s l o) (fit : FitList s.record.profile o) (b : Slice U8) (len : Usize) (out) (ho : out.val.length < 2 ^ 40)
    (lb : 12 ≤ b.val.length) (k0 : 0 < ((bytes b.val).getD 0 0).val) (k8 : ((bytes b.val).getD 0 0).val < 8) (hl' : len.val = 12 + toldBytes s.record.profile ((bytes b.val).getD 0 0).val) {y}
    (e : (do need (len.val ≤ b.val.length) .Malformed
             Memory.onList s o ((bytes b.val).getD 0 0).val ((bytes b.val).getD 11 0).val (piece (bytes b.val) 12 (len.val - 12)) : Try _).run = some y) :
    signer.step l s b len out ⦃ r l' out' => Stepped s l out r l' out' y ⦄ := by
  have lp := hl.places.length_eq
  simp only [run_need, Memory.onList, run_must] at e
  unfold signer.step
  step as ⟨k, hk⟩
  step as ⟨j, hj⟩
  rw [show ((bytes b.val).getD 0 0).val = k.val by rw [bytes_getD (by omega), hk]] at e k0 k8 hl'
  rw [show ((bytes b.val).getD 11 0).val = j.val by rw [bytes_getD (by omega), hj]] at e
  simp only [lift, bind_tc_ok]
  generalize hi : UScalar.cast .Usize j = i
  replace hi : j.val = i.val := by scalar_tac
  rw [hi] at e
  split
  · rw [if_neg (by scalar_tac)] at e; cases e; exact (spec_ok _).2 ⟨rfl, rfl, rfl⟩
  have c : len.val ≤ b.val.length := by scalar_tac
  rw [if_pos c] at e
  split
  · rw [List.getElem?_eq_none (by scalar_tac)] at e; cases e; exact (spec_ok _).2 ⟨rfl, rfl, rfl⟩
  obtain ⟨x, ex⟩ : ∃ x, o.places[i.val]? = some x := ⟨_, List.getElem?_eq_getElem (by scalar_tac)⟩
  rw [ex, Option.elim_some] at e
  have told := slice_range b 12#usize len (len := len.val - 12) (by simp; omega) (by simp; omega)
  clear hk hj hi
  split
  · replace e : (liftM (need (i.val = 0) .Malformed) >>= fun _ => (·, []) <$> o.seeded s _ : Try _).run = _ := e
    rw [run_need] at e
    split
    · rw [if_pos (by scalar_tac), run_map] at e
      obtain ⟨z, ez, rfl⟩ := Option.map_eq_some_iff.1 e
      exact spec_bind told fun t ⟨ht, lt⟩ => spec_bind (seeds_spec A.words hs hl fit out t (by rw [lt, hl', Nat.add_sub_cancel_left]; rfl) (ht ▸ ez))
        fun ⟨_, _⟩ q => (spec_ok _).2 q
    · rw [if_neg (by scalar_tac)] at e; cases e; exact (spec_ok _).2 ⟨rfl, rfl, rfl⟩
  · exact mask_step A hs hl fit out ho i ex e
  · exact spec_bind told fun t ⟨ht, _⟩ => open_step A hs hl fit out ho i ex t (ht ▸ e)
  · exact spec_bind told fun t ⟨ht, _⟩ => answer_step A hs hl fit out ho i ex t (ht ▸ e)
  · replace e : ((o, ·) <$> o.respond s i.val x : Try _).run = _ := e
    obtain ⟨z, ez, rfl⟩ := Option.map_eq_some_iff.1 (run_map .. ▸ e)
    exact spec_bind (respond_step A hs hl fit out ho i ex ez) fun ⟨_, _⟩ q => (spec_ok _).2 q
  · replace e : ((·, []) <$> o.shows s i.val x _ : Try _).run = _ := e
    obtain ⟨z, ez, rfl⟩ := Option.map_eq_some_iff.1 (run_map .. ▸ e)
    exact spec_bind told fun t ⟨ht, lt⟩ => spec_bind (show_step A.words hs hl fit out t (by rw [lt, hl', Nat.add_sub_cancel_left]; rfl) i ex (ht ▸ ez))
      fun ⟨_, _⟩ q => (spec_ok _).2 q
  · replace e : (liftM (need (i.val = 0) .Malformed) >>= fun _ => pure (o, []) : Try _).run = _ := e
    rw [run_need] at e
    split
    · rw [if_pos (by scalar_tac)] at e; cases e; exact (spec_ok _).2 ⟨rfl, hl, fit, by simp⟩
    · rw [if_neg (by scalar_tac)] at e; cases e; exact (spec_ok _).2 ⟨rfl, rfl, rfl⟩
  · rename_i a1 a2 a3 a4 a5 a6 a7
    have : k.val ≠ 1 ∧ k.val ≠ 2 ∧ k.val ≠ 3 ∧ k.val ≠ 4 ∧ k.val ≠ 5 ∧ k.val ≠ 6 ∧ k.val ≠ 7 :=
      ⟨val_ne a1, val_ne a2, val_ne a3, val_ne a4, val_ne a5, val_ne a6, val_ne a7⟩
    omega

theorem entry_spec (hs : FitLasting G.s) (h : IsMemory G m) (f : FitMemory G.s.record.profile m) (a : Option Approval) (b : Slice U8) (out)
    (ho : out.val.length < 2 ^ 40) (lb : 0 < b.val.length) {y m'} (e : m.entry G.s a (bytes b.val) = some (y, m')) :
    Signer.entry G a b out ⦃ r G' a' out' => Next G G' m' ∧ a' = (if (bytes b.val).getD 0 0 = 0 then none else a) ∧ Answers out r out' y ⦄ := by
  have W := A.words
  have big := usize_big
  obtain ⟨k, ek, hk⟩ := spec_imp_exists (Slice.index_usize_spec b 0#usize lb)
  have k0 : ((bytes b.val).getD 0 0).val = k.val := by rw [bytes_getD lb, hk]; rfl
  have kinds : view.LIST.val = 0 ∧ view.SHOW.val = 6 ∧ view.CLOSE.val = 7 ∧ view.SPEND.val = 8 := by simp [view.LIST, view.SHOW, view.CLOSE, view.SPEND]
  simp only [Memory.entry, bytes_length] at e
  simp only [Signer.entry, ek, bind_tc_ok, Fin.ext_iff, k0, Fin.val_zero]
  clear hk
  split
  · have c : k.val = 0 := by scalar_tac
    rw [if_pos (k0.trans c)] at e
    obtain ⟨r, er, e⟩ := Option.map_eq_some_iff.1 e
    refine spec_bind (start_step W hs h f a b out ho er) fun ⟨r', G', out'⟩ q => (spec_ok _).2 ?_
    rcases r with _ | r <;> cases e
    · obtain ⟨rfl, rfl, rfl⟩ := q; exact ⟨⟨rfl, h⟩, (if_pos c).symm, rfl, rfl⟩
    · exact ⟨q.2.1, (if_pos c).symm, q.1, q.2.2⟩
  have c0 : k.val ≠ 0 := by scalar_tac
  rw [if_neg (k0 ▸ c0)] at e
  simp only [if_neg c0]
  split
  · rw [if_pos (.inl (by scalar_tac))] at e; cases e; exact (spec_ok _).2 ⟨⟨rfl, h⟩, rfl, rfl, rfl⟩
  split
  · rw [if_pos (.inr (by scalar_tac))] at e; cases e; exact (spec_ok _).2 ⟨⟨rfl, h⟩, rfl, rfl, rfl⟩
  have l12 : 12 ≤ b.val.length := by scalar_tac
  rw [if_neg (by scalar_tac)] at e
  obtain ⟨short, es, hshort, ls⟩ := spec_imp_exists (slice_range b 1#usize 11#usize (len := 10) (by simp) (by simp; omega))
  obtain ⟨j, ej, hj⟩ := spec_imp_exists (Slice.index_usize_spec b 11#usize (by simp; omega))
  have j0 : ((bytes b.val).getD 11 0).val = j.val := by rw [bytes_getD (by omega), hj]; rfl
  replace hshort : bytes short.val = piece (bytes b.val) 1 10 := hshort
  simp only [es, ej, bind_tc_ok, lift]
  rw [← hshort] at e
  clear hj
  split
  · rw [if_pos (by scalar_tac), j0] at e
    refine spec_bind (spend_spec W h f short ls j) fun ⟨r, G'⟩ q => (spec_ok _).2 ?_
    by_cases c : 3 < j.val
    · rw [if_pos c] at e; cases e
      obtain ⟨rfl, rfl⟩ := (if_pos c).mp q
      exact ⟨⟨rfl, h⟩, rfl, rfl, rfl⟩
    · rw [if_neg c] at e; cases e
      have q := (if_neg c).mp q
      exact ⟨q.2, rfl, ⟨_, q.1, rfl⟩, by simp⟩
  have k8 : k.val < 8 := by scalar_tac
  rw [if_neg (by omega)] at e
  refine spec_bind (told_bytes_spec W hs.record.row k) fun t ⟨ht, t289⟩ => spec_bind (add_ok _ _ (by simp; omega)) fun len hl => ?_
  replace hl : len.val = 12 + toldBytes G.s.record.profile ((bytes b.val).getD 0 0).val := by rw [hl, ht, k0]; rfl
  refine spec_bind (find_spec W h.lists short) fun o ho' => ?_
  rw [List.findIdx?_eq_fst_find?_zipIdx] at ho'
  rw [← hl] at e
  split at e
  · rename_i q
    obtain rfl : o = none := by simpa [q] using ho'
    cases e
    simp only [← apply_ite ok, bind_tc_ok, k0]
    by_cases c : (k.val = 6 ∨ k.val = 7) ∧ len.val ≤ b.val.length
    · rw [if_pos c, if_pos (by split_ifs <;> scalar_tac)]; exact (spec_ok _).2 ⟨⟨rfl, h⟩, rfl, ⟨_, rfl, rfl⟩, by simp⟩
    · rw [if_neg c, if_neg (by split_ifs <;> scalar_tac)]; exact (spec_ok _).2 ⟨⟨rfl, h⟩, rfl, rfl, rfl⟩
  rename_i x n q
  obtain ⟨l, rfl, rfl⟩ : ∃ l, o = some l ∧ l.val = n := by simpa [q] using ho'
  obtain ⟨el, -⟩ := found q
  obtain ⟨hl0, il⟩ := forall₂_at h.lists el
  have ll := (List.getElem?_eq_some_iff.1 el).1
  obtain ⟨r, er, e⟩ := Option.map_eq_some_iff.1 e
  simp only [alloc.vec.Vec.index_mut_slice_index]
  refine spec_bind (alloc.vec.Vec.index_mut_usize_spec _ l hl0) fun ⟨l1, back⟩ ⟨e1, e2⟩ => ?_
  subst e1 e2
  refine spec_bind (step_spec A hs il (f.lists x (List.mem_of_getElem? el)).1 b len out ho l12 (by omega) (by omega) hl er) fun ⟨z, l2, out1⟩ st => ?_
  simp only [uncurry_apply_pair, passed_eq, lasting_holds, bind_tc_ok, if_true]
  rcases r with e' | r <;> cases e
  · obtain ⟨rfl, rfl, rfl⟩ := st
    simp only [core.result.Result.is_err, bind_tc_ok, if_true, set_same, bind_assoc_eq, core.result.Result.Insts.CoreOpsTry.branch, passed_on,
      uncurry_apply_pair]
    exact spec_bind (close_all f _ ▸ drop_spec h f l ll) fun _ q => (spec_ok _).2 ⟨q, rfl, rfl, rfl⟩
  obtain ⟨rfl, il', -, eo⟩ := st
  rw [run_need] at er
  obtain ⟨c, er⟩ := ite_ok er
  obtain ⟨y, ey, act⟩ := onList_acts er
  obtain ⟨-, k2, -, -, k5⟩ := act.keeps (p := G.s.record.profile) ey
  have f' := fit_set f el k2 (k5 (f.lists x (List.mem_of_getElem? el)))
  have h' : IsMemory { G with lists := G.lists.set l l2 } { m with lists := m.lists.set l.val r.1 } :=
    ⟨h.salt, h.live, h.stock, by simpa using forall₂_set h.lists l.val il'⟩
  have ll' : l.val < (m.lists.set l.val r.1).length := by simpa using ll
  simp only [core.result.Result.is_err, bind_tc_ok, Bool.false_eq_true, if_false, core.result.Result.Insts.CoreOpsTry.branch, k0, j0]
  refine spec_bind (Pₘ := fun z => Next G z.1 _ ∧ z.2 = out1) ?_ fun ⟨G', _⟩ ⟨q1, q2⟩ => (spec_ok _).2 ⟨q1, rfl, ⟨_, rfl, rfl⟩, (congrArg (fun v : alloc.vec.Vec U8 => bytes v.val) q2).trans eo⟩
  split
  · rw [if_pos (show k.val = 7 by scalar_tac)]
    exact spec_bind (close_all f' _ ▸ drop_spec h' f' l ll') fun _ q => (spec_ok _).2 ⟨q, rfl⟩
  rw [if_neg (show ¬ k.val = 7 by scalar_tac)]
  split
  · have k6 : k.val = 6 := by scalar_tac
    have l13 : 12 < b.val.length := by rw [hl, k0, k6] at c; simp only [toldBytes] at c; omega
    refine spec_bind (Slice.index_usize_spec b 12#usize l13) fun u hu => ?_
    have u0 : ((bytes b.val).getD 12 0).val = u.val := by rw [bytes_getD l13, hu]; rfl
    simp only [u0]
    clear hu
    split
    · rw [if_pos ⟨k6, by scalar_tac⟩, bind_assoc_eq]
      refine spec_bind (add_ok _ _ (by scalar_tac)) fun i hi => spec_bind (close_spec h' f' l i ll') fun _ q => (spec_ok _).2 ⟨?_, rfl⟩
      rwa [show i.val = j.val + 1 by scalar_tac] at q
    · rw [if_neg fun q => by scalar_tac, bind_tc_ok]; exact (spec_ok _).2 ⟨⟨rfl, h'⟩, rfl⟩
  · rw [if_neg fun q => by scalar_tac]; exact (spec_ok _).2 ⟨⟨rfl, h'⟩, rfl⟩

end Refine.OutsideTables.Proof.Sign
