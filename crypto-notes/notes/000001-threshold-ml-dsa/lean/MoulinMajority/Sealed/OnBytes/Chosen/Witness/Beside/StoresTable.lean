import MoulinMajority.Sealed.OnBytes.Chosen.Tables.Strings
import MoulinMajority.Sealed.OnBytes.Chosen.Witness.Beside.RunRound
/-! # The run beside a corrupt member: StoresTable -/
noncomputable section
namespace MoulinMajority.Sealed.OnBytes.Chosen.Making.Seen.Beside
open Classical Finset Common Common.Threshold Shared.Games Moulin.Proof
open Common.Hop (eval eval_bind eval_pure eval_map eval_call eval_each eval_via eval_ask eval_ret)
open MoulinMajority.Sessions (types Mac Memory Need Out Batch Phase hear send)
open MoulinMajority.ByteMove.Run (zeros)
open MoulinMajority.Beside.ByteMove.Run (Tri Sit commonOf privateOf listOf handOf sumOf Plain)
open Moulin.Proof.Box (Ora X)
open Moulin.Engine (nth)
open Function (update update_self update_of_ne)
open RealKem (Purse)
variable {α β : Type} (g : Oracles) (T : Table Tri) (m : Mac) (i : Sit)
/-- The answers to party i. -/
def asks : (x : Wish Tri) → x.Ans
  | .old _ x => eval (fun z => ω g T m (.inl z)) (x.real i 0 0)
  | .cts _ => 0
  | .send .. => 0
  | .flow j _ _ out => if out then T i j else T j i
  | .wide .. => 0
  | .cohort _ => 0
def Good (b : Purse Tri) : Prop := b.pk = pk ∧ ∀ y ∈ b.made, y.2 = 0
def did (p : Real Tri α) (b : Purse Tri) : α × Purse Tri := eval (ω g T m) (p.serve (RealKem.Purse.use kem i) b)
def Gives (p : Real Tri α) (a : α) : Prop := ∀ b, Good b → (did g T m i p b).1 = a ∧ Good (did g T m i p b).2
variable {g T m i}
theorem did_bind (p : Real Tri α) (f : α → Real Tri β) (b) : did g T m i (p >>= f) b = did g T m i (f (did g T m i p b).1) (did g T m i p b).2 := by
  unfold did; exact (congrArg _ (Prog.serve_bind ..)).trans (eval_bind ..)
theorem Gives.pure (a : α) : Gives g T m i (pure a) a := fun _ h => ⟨rfl, h⟩
theorem Gives.bind {p : Real Tri α} {f : α → Real Tri β} {a b} (h : Gives g T m i p a) (h' : Gives g T m i (f a) b) : Gives g T m i (p >>= f) b := fun z u => by
  rw [did_bind, (h z u).1]; exact h' _ (h z u).2
theorem Gives.bind' {p : Real Tri α} {f : α → Real Tri β} {b} (h : ∀ z, Good z → Good (did g T m i p z).2) (h' : ∀ a, Gives g T m i (f a) b) :
    Gives g T m i (p >>= f) b := fun z u => by rw [did_bind]; exact h' _ _ (h z u)
theorem gives_point (x : Point Tri) : Gives g T m i (point x) (ω g T m (.inl (.inr x))) := fun _ h => ⟨rfl, h⟩
theorem gives_more (x : More Tri) : Gives g T m i (more x) (ω g T m (.inr x)) := fun _ h => ⟨rfl, h⟩
theorem secret_good (j c z) (h : Good z) : Good (did g T m i (Chosen.kem (.secret j c)) z).2 := h
theorem gen_eq (u : Dig) : (kem.gen u).1 = List.ofFn u ++ List.replicate 1504 0 := rfl
theorem even (u : Dig) : (kem.gen u).1.getD 1567 0 = 0 := by
  rw [gen_eq, List.getD_append_right _ _ _ _ (by rw [List.length_ofFn]; norm_num), List.length_ofFn]; decide +kernel
theorem enc_plain {y : Bytes} (h : y.getD 1567 0 ≠ 1) (m) : kem.enc y m = (List.ofFn m ++ List.replicate 1536 0, m) := if_neg h
theorem enc_even (u m) : kem.enc (kem.gen u).1 m = (List.ofFn m ++ List.replicate 1536 0, m) := enc_plain (by rw [even]; decide) m
theorem enc_odd {y : Bytes} (h : y.getD 1567 0 = 1) (m) : kem.enc y m = (List.replicate 1568 0, m) := if_pos h
theorem asCt_zero : RealKem.asCt (List.replicate 1568 0) = 0 := funext fun n => by
  rw [RealKem.asCt, List.getD_eq_getElem?_getD, List.getElem?_replicate]; split <;> rfl
theorem encaps_zero (y : Bytes) : RealKem.encaps kem y 0 = (0, 0) := by
  by_cases h : y.getD 1567 0 = 1
  · rw [RealKem.encaps, show kem.enc y 0 = (List.replicate 1568 0, 0) from if_pos h, asCt_zero]
  · rw [RealKem.encaps, enc_plain h]; exact Seen.encaps_zero y
theorem gives_encaps (j) : Gives g T m i (Chosen.kem (.encaps j 0)) 0 := fun z h => by
  have : did g T m i (Chosen.kem (.encaps j 0)) z = (0, { z with made := z.made ++ [((j, 0), 0)] }) := by
    show ((RealKem.encaps kem (z.pk j) 0).1, { z with made := z.made ++ [((j, (RealKem.encaps kem (z.pk j) 0).1), (RealKem.encaps kem (z.pk j) 0).2)] }) = _
    rw [encaps_zero]
  rw [this]
  exact ⟨rfl, h.1, fun y u => (List.mem_append.1 u).elim (h.2 y) fun u => by rw [List.mem_singleton.1 u]⟩
theorem gives_lift (p : Prog (OnBytes.Oracle Tri) (OnBytes.Oracle.Ans Tri) α) :
    Gives g T m i (p.via fun z => .ask (.inl (.inl z)) .ret) (eval (fun z => ω g T m (.inl z)) p) := fun z h => by
  have : did g T m i (p.via fun z => .ask (.inl (.inl z)) .ret) z = (eval (fun z => ω g T m (.inl z)) p, z) := by
    induction p with
    | ret a => rfl
    | draw q k ih => exact ih _
    | ask x k ih => exact ih _
  rw [this]; exact ⟨rfl, h⟩
theorem gives_key (j h) : Gives g T m i (keyOf i 0 j h) 0 := by
  cases h with
  | none => exact .pure _
  | some h =>
    rw [keyOf]; split_ifs
    · refine (gives_more _).bind (.bind' (secret_good _ _) fun k' => (gives_more _).bind ?_)
      rw [ω_half, ω_half]; exact .pure _
    refine .bind' (secret_good _ _) fun k => (gives_more _).bind (.bind' (secret_good _ _) fun k' => (gives_more _).bind ?_)
    rw [ω_half, ω_half]; exact .pure _
theorem gives_keys (κ : Ring Tri) (l : List Sit) : Gives g T m i (l.mapM fun j => (j, ·) <$> keyOf i 0 j (κ j)) (l.map (·, 0)) := by
  induction l with
  | nil => exact .pure _
  | cons j l ih => rw [List.mapM_cons]; exact Gives.bind (Gives.bind (gives_key j _) (.pure _)) (ih.bind (.pure _))
theorem gives_wish (hT : Plain T) (x : Wish Tri) : Gives g T m i (x.real i 0 0) (asks g T m i x) := by
  cases x with
  | old κ x =>
    refine (gives_keys κ _).bind ?_
    have : (fun j => (((peers i x).map (·, (0 : Dig))).lookup j).getD 0) = 0 := funext fun j => by
      cases u : ((peers i x).map (·, (0 : Dig))).lookup j with
      | none => rfl
      | some c =>
        obtain ⟨l₁, l₂, e, -⟩ := List.lookup_eq_some_iff.1 u
        obtain ⟨_, -, e⟩ := List.mem_map.1 (show (j, c) ∈ (peers i x).map (·, (0 : Dig)) by rw [e]; simp); cases e; rfl
    rw [this]; exact gives_lift _
  | cts c => have := gives_point (g := g) (T := T) (m := m) (i := i) (.hash (.part c.bytes)); rw [ω_point, pt_hash] at this; exact this
  | send s t j =>
    refine Gives.bind ((gives_point _).bind (gives_point _)) ((gives_more _).bind ?_)
    rw [ω_coins]; split_ifs
    · rw [show pad 0 = 0 from funext fun n => by unfold pad; split <;> rfl]; exact .pure _
    · exact gives_encaps _
  | flow j h rid out =>
    refine (gives_key j h).bind ((gives_point _).bind ((gives_point _).bind ((gives_more _).bind ?_)))
    have e (rk a b) : update (ω g T m (.inl (.inr (.streams rk a b))) : PairStreams) .online (ω g T m (.inr (.pad 0 rid a b))) = T a b := funext fun u => by
      by_cases v : u = .online
      · subst v; rw [update_self, ω_pad]
      · rw [update_of_ne v, ω_point, pt_streams hT _ _ _ _ v]
    rw [e]; cases out <;> exact .pure _
  | wide s th =>
    refine Gives.bind ((gives_point _).bind (gives_point _)) ((gives_point _).bind ((gives_more _).bind ((gives_more _).bind ?_)))
    rw [ω_wide]; exact fun _ h => ⟨wide_zero, h⟩
  | cohort y => have := gives_more (g := g) (T := T) (m := m) (i := i) (.cohort y); rw [ω_cohort] at this; exact this
theorem gives_acts (hT : Plain T) (p : Acts Tri α) : Gives g T m i (p.via (Wish.real i 0 0)) (eval (asks g T m i) p) := by
  induction p with
  | ret a => exact .pure _
  | draw q k ih => exact ih _
  | ask x k ih => exact (gives_wish hT x).bind (ih _)
theorem total_zero (l : List Sit) : total (l.map fun _ => (0 : Mark)) = 0 := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.map_cons, total, List.foldr_cons, ← total, ih]; rfl
theorem quiet : Quiet g T i (asks g T m i) where
  ora _ _ := rfl
  hash _ x := (ω_point _).trans (pt_hash _)
  cts _ := rfl
  nonce _ s := (eval_bind ..).trans ((ω_point _).trans (pt_nonce ..))
  due _ v s := by
    refine (eval_map ..).trans (decide_eq_true ?_)
    rw [eval_mapM]
    exact (total_zero _).symm.trans (congrArg total (List.map_congr_left fun j _ => ((ω_point _).trans (pt_mark ..)).symm))
  check _ j v x u w := (eval_map ..).trans (decide_eq_true ((ω_point _).trans (pt_echo _ _ _ _ x u w)).symm)
  flow _ _ _ _ := rfl
  wide _ _ := rfl
  cohort _ := rfl
theorem keys_pk : MoulinMajority.Beside.ByteMove.Run.Keys pk := ⟨fun a b e => by
  have := congrArg (fun y : Bytes => (y.getD 0 0).val) e; have u : a.val < 3 := a.2; have v : b.val < 3 := b.2
  have z (c : Sit) : (pk c).getD 0 0 = .ofNat 256 c := by
    show (List.ofFn (seed c) ++ _).getD 0 0 = _
    rw [List.ofFn_succ]; rfl
  simp only [z, Fin.val_ofNat] at this; exact Fin.ext (by omega), fun c => by
  show (List.ofFn (seed c) ++ List.replicate 1504 0).length = _
  rw [List.length_append, List.length_ofFn, List.length_replicate]⟩
theorem key_in {q : Sit → Bytes} (l : ∀ j, (q j).length = 1568) (rest : Bytes) (c : Sit) : keyAt (site.header Tri ++ ((Tri.members 0).sort (· ≤ ·)).flatMap q ++ rest) c = q c := by
  rw [MoulinMajority.Witness.Beside.trio_on_zero, MoulinMajority.Beside.ByteMove.Run.Walk.sorted, keyAt, List.append_assoc, ← List.drop_drop, List.drop_left' (show (site.header Tri).length = 3 from List.length_map ..)]
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc]
  rcases MoulinMajority.Beside.ByteMove.Run.Walk.sit c with rfl | rfl | rfl
  · exact List.take_left' (l _)
  · exact (congrArg _ (List.drop_left' (l _))).trans (List.take_left' (l _))
  · rw [← List.append_assoc]
    exact (congrArg _ (List.drop_left' (by rw [List.length_append, l, l]; rfl))).trans (List.take_left' (l _))
theorem labels : site.Labelled pk :=
  labelled (MoulinMajority.Witness.Beside.trio_ok 1) (by rw [show site.home = 0 from rfl, MoulinMajority.Witness.Beside.trio_on_zero]; decide) (fun j _ => keys_pk.2 j) fun _ _ _ _ e => keys_pk.1 e
theorem listed_len (j : Sit) : (listedKey j).length = 1568 := by
  unfold listedKey; split_ifs
  · rw [List.length_append, List.length_replicate]; rfl
  · exact keys_pk.2 j
theorem listed_bad : (listedKey bad).getD 1567 0 = 1 := by
  rw [listedKey, if_pos rfl, List.getD_append_right _ _ _ _ (by rw [List.length_replicate]), List.length_replicate]; rfl
theorem listed_good {j : Sit} (h : j ≠ bad) : listedKey j = pk j := if_neg h
theorem about_key (j : Sit) : keyAt about j = listedKey j := key_in listed_len _ j
theorem listed_inj (a b : Sit) (e : listedKey a = listedKey b) : a = b := by
  have odd {c : Sit} (h : c ≠ bad) (v : listedKey bad = listedKey c) : False := by
    have := listed_bad; rw [v, listed_good h] at this; exact absurd ((even _).symm.trans this) (by decide)
  by_cases u : a = bad <;> by_cases v : b = bad
  exacts [u.trans v.symm, (odd v (u ▸ e)).elim, (odd u (v ▸ e.symm)).elim, keys_pk.1 ((listed_good u).symm.trans (e.trans (listed_good v)))]
theorem about_taken : site.Takes pk kem i about := by
  refine ⟨?_, ?_, fun j _ => (congrArg List.length (about_key j)).trans (listed_len j), fun a _ b _ e => listed_inj a b ((about_key a).symm.trans (e.trans (about_key b))),
    fun j m => (about_key j).trans (listed_good fun e => (mem_sdiff.1 m).2 (by rw [corrupt_eq, e]; exact mem_singleton_self _)),
    fun j _ => (congrArg List.length (about_key j)).trans (listed_len j)⟩
  · have l := listed_len
    rw [about, List.length_append, List.length_append, show (site.header Tri).length = 3 from List.length_map .., show site.home = 0 from rfl, MoulinMajority.Witness.Beside.trio_on_zero,
      MoulinMajority.Beside.ByteMove.Run.Walk.sorted]
    simp only [List.flatMap_cons, List.flatMap_nil, List.length_append, List.length_nil, l, zeros, List.length_replicate, card_univ, Fintype.card_fin]; rfl
  · rw [about, List.append_assoc]; exact List.take_left' (List.length_map ..)
theorem sorted_points : ((Tri.members 0).sort (· ≤ ·)).map Tri.point = [1, 2, 3] := by
  rw [MoulinMajority.Witness.Beside.trio_on_zero, MoulinMajority.Beside.ByteMove.Run.Walk.sorted]; rfl
theorem parts_eq : parts = [text "moulin-m-1", [1], [0], zeros 64, counted [1, 2, 3], [], text "sealed"] := by
  rw [parts, show site.home = 0 from rfl, sorted_points]
theorem shape_parts : site.shape (G := Tri) parts = some (tK, []) := by
  have s : ((Tri.members 0).filter fun i => (counted [1, 2, 3]).tail.contains (.ofNat 256 (Tri.point i))) = Tri.members 0 :=
    filter_true_of_mem fun j _ => by rcases MoulinMajority.Beside.ByteMove.Run.Walk.sit j with rfl | rfl | rfl <;> decide
  rw [parts_eq]
  exact (if_pos ⟨rfl, by rw [show site.home = 0 from rfl, s, sorted_points]⟩).trans (if_pos ⟨rfl, rfl, s, rfl⟩)
theorem order_at (l) {b : Bid} (h : b = .open 0 (encode parts) 0 0 about ∨ ∃ y, b = .feed 0 y) : eval (low g T m) (site.order pk kem i l b) = orderOf b := by
  obtain rfl | ⟨y, rfl⟩ := h
  · have d : decodeParts (encode parts) = some parts := MoulinMajority.ByteMove.Run.Ideal.decode_short (by rw [parts_eq]; decide) (by rw [parts_eq]; decide)
    rw [Site.order, d, Option.bind_some, shape_parts]
    dsimp only [Option.map_some]
    rw [if_pos labels, if_pos ⟨about_taken, by rw [parts_eq]; rfl⟩]; rfl
  · rfl
theorem eval_linked (bad z) (p : Octets Tri α) : eval (tbl g T m) ((onOracles p).serve ((onBytes site kem Tri).link bad i) z) = (eval (tbl g T m) p, z) := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact ih _
  | ask x k ih => exact ih _
theorem tablePart : TablePart := fun g T hT => ⟨funs T, fun m => ⟨asks g T m, fun _ => quiet, fun p => by
  rw [Model.play, Hop.fixed_bind]
  refine (PMF.mem_support_bind_iff ..).2 ⟨(([], ()), start.state, start.shared), ?_, eval_mem _ _⟩
  rw [Hop.fixed_map]
  refine (PMF.mem_support_map_iff ..).2 ⟨(([], ()), fun i => (start.state i).1, start.shared), ?_, rfl⟩
  refine (PMF.mem_support_bind_iff ..).2 ⟨fun _ => 0, PMF.mem_support_uniformOfFintype _, ?_⟩
  refine (PMF.mem_support_bind_iff ..).2 ⟨fun _ => 0, PMF.mem_support_uniformOfFintype _, ?_⟩
  exact (PMF.mem_support_bind_iff ..).2 ⟨seed, PMF.mem_support_uniformOfFintype _, (PMF.mem_support_pure_iff ..).2 rfl⟩, fun c i b hi h hb => by
  intro y
  obtain ⟨e, gd⟩ := gives_acts (g := g) (m := m) (i := i) hT ((c.state i).1.1.2.step i W (.inr (orderOf b))) (c.state i).1.2 ⟨h.pk i, h.made i⟩
  refine ⟨((did g T m i (((c.state i).1.1.2.step i W (.inr (orderOf b))).via (Wish.real i 0 0)) (c.state i).1.2).2, (c.state i).2.after y.1), ?_, fun j n u => h.clean j n (by simpa [Log.Corrupt, Log.add] using u), fun j => ?_, fun j => ?_, fun j => ?_⟩
  · rw [Model.answer, if_pos ⟨h.clean i hi, trivial, nofun⟩, eval_bind, eval_bind]
    have : eval (tbl g T m) (((onBytes site kem Tri).step i 0 (.inr b) () (c.state i)).serve ((onBytes site kem Tri).link c.log.Corrupt i) c.shared) =
        (((y.1, []), (((0, 0), y.2), (did g T m i (((c.state i).1.1.2.step i W (.inr (orderOf b))).via (Wish.real i 0 0)) (c.state i).1.2).2), (c.state i).2.after y.1), c.shared) := by
      refine (eval_linked _ _ _).trans (congrArg (·, c.shared) ?_)
      rw [eval_bind, h.pk i]
      dsimp only [Sum.elim_inr]
      rw [eval_map, eval_map, eval_lifted, order_at _ hb, eval_via, h.zero i]
      exact congrArg (fun z : Said Tri × Desk Tri => ((z.1, []), (((0, 0), z.2), _), (c.state i).2.after z.1)) e
    erw [this]; dsimp only [eval_pure]; congr!
  all_goals by_cases u : j = i
  all_goals first | (subst u; dsimp only; rw [update_self]) | (dsimp only; rw [update_of_ne u])
  exacts [h.zero j, gd.1, h.pk j, gd.2, h.made j]⟩⟩
end MoulinMajority.Sealed.OnBytes.Chosen.Making.Seen.Beside
