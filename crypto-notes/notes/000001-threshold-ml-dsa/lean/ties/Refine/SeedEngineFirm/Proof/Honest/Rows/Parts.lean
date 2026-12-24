import Refine.SeedEngineFirm.Proof.Honest.Rows.Form
/-! # The two parts of a point add up -/
noncomputable section
namespace Refine.SeedEngineFirm.Honest.Rows
open Aeneas Aeneas.Std Rust seed_engine Classical Function
open Refine.SeedEngine Refine.SeedEngine.Proof Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Proof Refine.SeedEngineFirm.Proof
open seed_engine.program hiding Ring Unit
open Common (Bytes)
open Refine.SeedEngine.Batch.Proof.Safe (step_mem exists_step bang bang_mem line_mem)
open Refine.SeedEngineFirm.Proof.Safe (online_of)
variable {aes : Cipher} {k : keys.Keys} {x : Member} {g h : Glass} {P : Plan} {m : Mem} {w c : ℕ} {ring : Ring} {a b d : Vec}

/-! ## Lists -/
section
variable {R : Type} [CommRing R]
theorem zip_zero (l : List R) : List.zipWith (· + ·) l (List.replicate l.length 0) = l := List.ext_getElem (by simp) (by simp)
theorem zip_assoc (a b c : List R) : List.zipWith (· + ·) (List.zipWith (· + ·) a b) c = List.zipWith (· + ·) a (List.zipWith (· + ·) b c) :=
  List.ext_getElem (by simp) fun _ _ _ => by simp [add_assoc]
theorem zip_four (a b c d : List R) : List.zipWith (· + ·) (List.zipWith (· + ·) a b) (List.zipWith (· + ·) c d) =
    List.zipWith (· + ·) (List.zipWith (· + ·) a c) (List.zipWith (· + ·) b d) :=
  List.ext_getElem (by simp; omega) fun _ _ _ => by simp [add_add_add_comm]
theorem zip_flat {α : Type} (l : List α) {f g : α → List R} (h : ∀ a ∈ l, (f a).length = (g a).length) :
    List.zipWith (· + ·) (l.flatMap f) (l.flatMap g) = l.flatMap fun a => List.zipWith (· + ·) (f a) (g a) := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.flatMap_cons, List.flatMap_cons, List.flatMap_cons, List.zipWith_append (h a (by simp)), ih fun b hb => h b (by simp [hb])]
theorem zip_getD {a b : List R} (h : a.length = b.length) (i : ℕ) : (List.zipWith (· + ·) a b).getD i 0 = a.getD i 0 + b.getD i 0 := by
  by_cases c : i < a.length
  · simp [List.getD_eq_getElem?_getD, c, h ▸ c]
  · simp [List.getD_eq_getElem?_getD, Nat.le_of_not_lt c, h ▸ Nat.le_of_not_lt c]
theorem zip_map {α : Type} (l : List α) (f g : α → R) : List.zipWith (· + ·) (l.map f) (l.map g) = l.map fun a => f a + g a := by
  rw [List.zipWith_map, List.zipWith_self]
theorem flat_length {α β : Type} (l : List α) {f g : α → List β} (h : ∀ a ∈ l, (f a).length = (g a).length) :
    (l.flatMap f).length = (l.flatMap g).length := by rw [List.length_flatMap, List.length_flatMap, List.map_congr_left h]
end

/-! ## Vectors -/
theorem has_zero (h : a.Has ring c) : a.add (.zero ring c) = a := by
  cases ring <;> obtain ⟨e, rfl⟩ := h <;> rw [e] <;> first | exact congrArg _ (zip_zero _) | simp [Vec.add, Vec.zero, zip_zero]
theorem has_assoc (h1 : a.Has ring c) (h2 : b.Has ring c) (h3 : d.Has ring c) : (a.add b).add d = a.add (b.add d) := by
  cases ring <;> obtain ⟨e1, -⟩ := h1 <;> obtain ⟨e2, -⟩ := h2 <;> obtain ⟨e3, -⟩ := h3 <;> rw [e1, e2, e3] <;>
    first | exact congrArg _ (zip_assoc ..) | simp [Vec.add, map_readAt_self, zip_assoc]
/-- The ring whose whole values have the form of the points of w. -/
def heldAs (P : Plan) (w : ℕ) : Ring := match (node P w).ring with
  | .Z _ => .L (Build.word (heldBits P w))
  | r => r
theorem heldAs_plain (h : ∀ n, (node P w).ring ≠ .Z n) : heldAs P w = (node P w).ring := by
  unfold heldAs; split
  exacts [absurd ‹_› (h _), rfl]
theorem held_has {s} (S : Stands P s m) (hw : w < P.nodes.val.length) (t : (m.points w).There) :
    (m.points w).Has (heldAs P w) (node P w).count.val ∧ ∀ n, (node P w).ring = .Z n → heldAs P w = .L (Build.word (heldBits P w)) ∧
      (Build.word (heldBits P w)).val = heldBits P w ∧ 1 ≤ heldBits P w := by
  have v := S.point hw
  by_cases c : ∃ n, (node P w).ring = .Z n
  · obtain ⟨n, e⟩ := c
    obtain ⟨a, j, -, q, b, -⟩ := (e ▸ v).z t
    obtain rfl := S.held w hw _ _ q
    have : (Build.word (heldBits P w)).val = heldBits P w := Mirror.word_val (by have := usize_big; omega)
    simp only [heldAs, e, true_and]
    exact ⟨by rw [q, Vec.Has, this]; exact two_has _ (by simp [pointsZ]), fun _ _ => ⟨this, by omega⟩⟩
  · exact ⟨heldAs_plain (not_exists.1 c) ▸ (v.has t (.inr (not_exists.1 c))).2, fun n e => absurd ⟨n, e⟩ c⟩
theorem bent_heldAs (s) : heldAs (bent P s) w = heldAs P w := by simp only [heldAs, Mirror.bent_ring, Mirror.bent_held]
theorem mirror_has {M} (h : IsMirror M g) (hw : w < g.plan.nodes.val.length) (t : (g.mem.points w).There) :
    (g.mem.points w).Has (heldAs g.plan w) (node g.plan w).count.val := by
  simpa [bent_heldAs] using (held_has (Mirror.stands h) (hw.trans_eq Mirror.bent_len.symm) t).1
theorem has_bit (h : a.Has .Bit c) : ∃ l, a = .k l ∧ l.length = c := ⟨_, h⟩

theorem linear_add {G H X U V : ℕ → Vec} (N : NodeOk P w) (two : 2 * P.publics.val.length ≤ Usize.max) (lo : Local (node P w).op)
    (no : ∀ U, (node P w).op ≠ .OfSet U) (hx : ∀ a ∈ operands (node P w).op, (G a).add (H a) = X a ∧
      (G a).Has (heldAs P a) (node P a).count.val ∧ (H a).Has (heldAs P a) (node P a).count.val ∧ ∀ n, (node P a).ring = .Z n →
        ∃ j, heldAs P a = .L j ∧ 1 ≤ j.val)
    (hu : ∀ p ∈ coefficients (node P w).op, ((shown P p).ring = .Bit → (U p).Has .Bit (shown P p).count.val) ∧
      ((∃ a, (node P w).op = .And a (Build.word p)) → V (p + P.publics.val.length) = U p) ∧ (IsPicks (shown P p) → V p = U p)) :
    (linear (Mirror.bentNode false P.publics.val.length (node P w)) G V).add (linear (Mirror.bentNode true P.publics.val.length (node P w)) H U) =
      linear (node P w) X U := by
  have N := N.2.2.2.2
  have bits {a} (ha : a ∈ operands (node P w).op) (f : Feeds P w a) : ∃ p q, G a = .k p ∧ H a = .k q ∧ X a = .k (List.zipWith (· + ·) p q) ∧
      p.length = (node P a).count.val ∧ q.length = (node P a).count.val := by
    obtain ⟨e, h1, h2, -⟩ := hx a ha
    rw [heldAs_plain (by simp [f.2.1]), f.2.1] at h1 h2
    exact ⟨_, _, h1.1, h2.1, by rw [← e, h1.1, h2.1]; rfl, h1.2, h2.2⟩
  simp only [linear, Mirror.bentNode, bentOp, Bool.false_eq_true, if_false, if_true]
  generalize (node P w).op = op at *
  cases op with
  | Xor a b =>
    obtain ⟨p, q, e1, e2, e3, -⟩ := bits (a := a.val) (by simp [operands]) N.2.1.1
    obtain ⟨p', q', e4, e5, e6, -⟩ := bits (a := b.val) (by simp [operands]) N.2.2.1
    simp only [e1, e2, e3, e4, e5, e6, Vec.add, zip_four]
  | Not a =>
    obtain ⟨p, q, e1, e2, e3, l1, -⟩ := bits (a := a.val) (by simp [operands]) N.2.1
    dsimp only
    rw [Mirror.vec_val (by simp; scalar_tac)]
    simp [e1, e2, e3, Vec.add, Vec.ks, zip_assoc, ← N.2.2, ← l1]
  | Flip a u =>
    obtain ⟨p, q, e1, e2, e3, l1, -⟩ := bits (a := a.val) (by simp [operands]) N.2.1.1
    obtain ⟨r, e4, -⟩ := has_bit ((hu u.val (by simp [coefficients])).1 N.2.2.1.2.1)
    dsimp only
    rw [Mirror.vec_val (by simp; scalar_tac)]
    simp [e1, e2, e3, e4, Vec.add, Vec.ks, zip_assoc, ← N.2.1.2, ← l1]
  | And a u =>
    obtain ⟨p, q, e1, e2, e3, -⟩ := bits (a := a.val) (by simp [operands]) N.2.1.1
    obtain ⟨h1, h2, -⟩ := hu u.val (by simp [coefficients])
    obtain ⟨r, e4, -⟩ := has_bit (h1 N.2.2.1.2.1)
    have := N.2.2.1.1
    simp only [Mirror.word_val (show u.val + P.publics.val.length ≤ Usize.max by omega), h2 ⟨a, by rw [← Mirror.word_eq rfl]⟩, e1, e2, e3, e4,
      Vec.add, Vec.mul]
    exact congrArg _ (List.ext_getElem (by simp) fun _ _ _ => by simp [add_mul])
  | Sum l one =>
    have all : ∀ a ∈ l.val, _ := fun a ha => bits (a := a.val) (List.mem_map_of_mem ha) (N.2.2 a ha).1
    have e : List.replicate (node P w).count.val (bitK one) =
        List.zipWith (· + ·) (List.replicate (node P w).count.val (bitK false)) (List.replicate (node P w).count.val (bitK one)) := by simp
    dsimp only
    conv_rhs => rw [e]
    generalize List.replicate _ (bitK false) = y
    generalize List.replicate _ (bitK one) = z
    generalize l.val = l at all
    induction l generalizing y z with
    | nil => rfl
    | cons a l ih =>
      obtain ⟨p, q, e1, e2, e3, -⟩ := all a (by simp)
      simp only [List.foldl_cons, e1, e2, e3, Vec.add, zip_four y z]
      exact ih _ _ fun b hb => all b (by simp [hb])
  | Concat l =>
    have all : ∀ a ∈ l.val, _ := fun a ha => bits (a := a.1.val) (List.mem_map_of_mem (f := (·.1.val)) ha) (N.2.2 a ha).1
    simp only [Vec.add]
    rw [zip_flat _ fun a ha => by obtain ⟨p, q, e1, e2, -, l1, l2⟩ := all a ha; simp [e1, e2, Vec.ks, l1, l2]]
    refine congrArg _ (List.flatMap_congr fun a ha => ?_)
    obtain ⟨p, q, e1, e2, e3, -⟩ := all a ha
    simp only [e1, e2, e3, Vec.ks, List.take_zipWith, List.drop_zipWith]
  | Low a =>
    obtain ⟨e, h1, h2, z⟩ := hx a.val (by simp [operands])
    obtain ⟨n, en⟩ := N.2.2.1
    obtain ⟨j, ej, pos⟩ := z n en
    rw [ej] at h1 h2
    dsimp only
    rw [← e, h1.1, h2.1]
    simp only [Vec.add, Vec.lows, map_readAt_self]
    exact congrArg _ (List.ext_getElem (by simp) fun _ _ _ => by
      simp only [List.getElem_zipWith, List.getElem_map, readAt_gen pos, map_add])
  | Pick l p =>
    have all : ∀ a ∈ l.val, _ := fun a ha => bits (a := a.val) (List.mem_map_of_mem ha) (N.2.2.2.2.2.2.1 a ha)
    have len : ∀ a ∈ l.val, (G a.val).ks.length = (H a.val).ks.length := fun a ha => by
      obtain ⟨p, q, e1, e2, -, l1, l2⟩ := all a ha; rw [e1, e2]; exact l1.trans l2.symm
    have e : (l.val.flatMap fun a => (X a.val).ks) = List.zipWith (· + ·) (l.val.flatMap fun a => (G a.val).ks) (l.val.flatMap fun a => (H a.val).ks) := by
      rw [zip_flat _ len]
      refine List.flatMap_congr fun a ha => ?_
      obtain ⟨p, q, e1, e2, e3, -⟩ := all a ha
      simp only [e1, e2, e3, Vec.ks]
    simp only [(hu p.val (List.mem_singleton_self _)).2.2 N.2.2.2.1, Vec.add, zip_map, e, zip_getD (flat_length _ len)]
  | Zero => simp [Vec.zero, Vec.add]
  | OfSet U => exact absurd rfl (no U)
  | _ => exact lo.elim
theorem kept_run (F : FirmOk P) (r : P.run = true) {c} (e : keptAs P w = some c) : c.1 < P.steps.val.length ∧
    ∃ a ∈ (step P c.1).mask, ∃ o ∈ (step P c.1).out, a.val = c.2 ∧ o.val = w := by
  obtain ⟨hp, m⟩ := Mirror.kept_mem (p := c.1) (a := c.2) e
  simp only [keptBy, ((online_of F r).places _ hp).1.2.1, List.map_nil, List.append_nil, Option.mem_toList, Option.bind_eq_some_iff,
    Option.map_eq_some_iff, Prod.mk.injEq] at m
  obtain ⟨o, ho, a, ha, e1, e2⟩ := m
  exact ⟨hp, a, ha, o, ho, e2, e1⟩
theorem seeded (K : Either k) : Seeded k := ⟨K.keyed, K.fit.sets⟩

/-- If both mirrors form the wanted wires, they stay split. -/
theorem split_form (W : Words64) (K : Either k) (R : Ran aes k x) (O : Once x) (S : Split x g h) {wanted : List ℕ}
    (hw : ∀ w ∈ wanted, w < x.plan.nodes.val.length) (o1 : (g.form aes (some k) x.names wanted).1 = true) (o2 : (h.form aes none x.names wanted).1 = true) :
    Split x (g.form aes (some k) x.names wanted).2 (h.form aes none x.names wanted).2 ∧
      ∀ w ∈ wanted, ((g.form aes (some k) x.names wanted).2.mem.points w).There := by
  have L := ran_live R
  have F := ran_func R (single_of L.firm O)
  obtain ⟨s, X⟩ := ran_stands W K R
  have hP := firmMirrored_holds _ L.firm
  obtain ⟨P, gs, gm⟩ := g
  obtain ⟨Q, hs, hm⟩ := h
  obtain ⟨rfl, rfl, rfl, rfl⟩ := S.plans
  have no := fun w => no_set L.toBase (w := w)
  obtain ⟨names, en⟩ := L.names
  obtain ⟨M, A⟩ := form_typed (aes := aes) (names := names) (keys := some k) W hP S.typed.1 (by rintro _ ⟨⟩; exact ⟨seeded K, L.me.2.1⟩) hw
  obtain ⟨M', B⟩ := form_typed (aes := aes) (names := names) (keys := none) W hP S.typed.2 nofun hw
  rw [en] at A B
  obtain ⟨a1, a2, a3, a4, a5⟩ := form_gives hP no hw o1
  obtain ⟨b1, b2, b3, b4, b5⟩ := form_gives hP no hw o2
  have ta := gives_there hP no hw A a1 a2 (fun _ => rfl) a4 a5
  have tb := gives_there hP no hw B b1 b2 nofun b4 b5
  generalize (Glass.form aes _ (some k) _ _).2 = a at *
  generalize (Glass.form aes _ none _ _).2 = b at *
  have sp := S.publics
  dsimp only at a1 b1 a3 b3 a4 b4 sp
  have rd {v} (hv : v < x.plan.nodes.val.length) : Glass.reads ⟨x.plan, false, gm⟩ v = Glass.reads ⟨x.plan, true, hm⟩ v := by
    simp only [Glass.reads, Glass.bent, Mirror.bent_operands hv]
  have same (w) : Needs ⟨x.plan, false, gm⟩ wanted w ↔ Needs ⟨x.plan, true, hm⟩ wanted w := ⟨fun n => by
    induction n with
    | wanted c t => exact .wanted c fun q => t ((S.points _).1.2 q)
    | read n c t ih => exact .read ih (rd (Mirror.needs_lt hP hw n) ▸ c) fun q => t ((S.points _).1.2 q), fun n => by
    induction n with
    | wanted c t => exact .wanted c fun q => t ((S.points _).1.1 q)
    | read n c t ih => exact .read ih (rd (Mirror.needs_lt hP hw ih) ▸ c) fun q => t ((S.points _).1.1 q)⟩
  have both (w) : (a.mem.points w).There ↔ (b.mem.points w).There := by
    by_cases n : Needs ⟨x.plan, false, gm⟩ wanted w
    · exact iff_of_true (ta w n) (tb w ((same w).1 n))
    · rw [a4 w n, b4 w fun c => n ((same w).2 c)]; exact (S.points w).1
  have ha {w} (lt : w < x.plan.nodes.val.length) (t : (a.mem.points w).There) := a1 ▸ mirror_has A (a1 ▸ lt) t
  have hb {w} (lt : w < x.plan.nodes.val.length) (t : (a.mem.points w).There) := b1 ▸ mirror_has B (b1 ▸ lt) ((both w).1 t)
  refine ⟨⟨⟨a1, b1, a2, b2⟩, ⟨⟨M, A⟩, M', B⟩, fun w => ⟨both w, ?_⟩, fun w lt e t => ?_, a3 ▸ b3 ▸ S.publics⟩, fun w c => ?_⟩
  rotate_left
  · refine S.given w lt e (a4 w (fun n => ?_) ▸ t)
    rcases a5 w n with ⟨c, hc, -⟩ | ⟨-, ⟨⟨_, _, q⟩, -⟩ | ⟨q, -⟩⟩
    · simpa [e] using (hP.kept w c hc).2.1
    · simp [e] at q
    · rw [Glass.bent, (Mirror.bent_given w).2 e] at q; exact q
  · by_cases n : Needs ⟨x.plan, false, gm⟩ wanted w
    exacts [ta w n, a4 w n ▸ by_contra fun t => n (.wanted c t)]
  induction w using Nat.strong_induction_on with | h w ih =>
  intro t tx
  by_cases n : Needs ⟨x.plan, false, gm⟩ wanted w
  swap
  · rw [a4 w n] at t ⊢
    rw [b4 w fun c => n ((same w).2 c)]
    exact (S.points w).2 t tx
  have lt : w < x.plan.nodes.val.length := Mirror.needs_lt hP hw n
  have two := Mirror.twice hP
  rcases a5 w n with ⟨c, hc, q⟩ | ⟨kn, q⟩ <;> rcases b5 w ((same w).1 n) with ⟨c', hc', q'⟩ | ⟨kn', q'⟩
  · obtain rfl := Option.mem_unique hc hc'
    obtain ⟨hp, u, hu, o, ho, e1, rfl⟩ := kept_run L.firm L.run hc
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 (Safe.has_public L.firm hp)
    obtain ⟨W1, W2, W3⟩ := place_wires hP.framed hp
    obtain ⟨-, tu, e⟩ := F.kept _ hp u hu o ho v hv tx
    simp only [Bool.false_eq_true, if_false, if_true, Check.shownAt, hv, Option.elim, b3, (sp _ (W3 v hv).1).1, ← e1] at q q'
    have nz := (hP.kept _ c hc).2.2
    have r : heldAs x.plan u.val = (step x.plan c.1).ring := (heldAs_plain (by rw [(W1 u hu).2.1, ← (W2 o ho).1.2.1]; exact nz)).trans (W1 u hu).2.1
    have h1 := ha (W1 u hu).1 (q ▸ t)
    have h2 := hb (W1 u hu).1 (q ▸ t)
    have h3 := ((X.publics.at (W3 v hv).1 (W3 v hv).2.2.2).has q'.1).2
    rw [r, (W1 u hu).2.2] at h1 h2
    rw [(W3 v hv).2.1, (W3 v hv).2.2.1] at h3
    rw [q, q'.2, e, ← has_assoc h1 h2 h3, ih _ (e1 ▸ (hP.kept _ c hc).1) (q ▸ t) tu]
  · simp [show keptAs x.plan w = none from kn'] at hc
  · simp [show keptAs x.plan w = none from kn] at hc'
  rcases q with ⟨⟨r, i, d⟩, q⟩ | ⟨l, f, q⟩ <;> rcases q' with ⟨⟨r', i', d'⟩, q'⟩ | ⟨l', f', q'⟩
  · have h2 := hb lt t
    have z : b.mem.points w = .zero (heldAs x.plan w) (node x.plan w).count.val := by
      rw [q', if_pos rfl]
      show zeroAt x.plan w = _
      unfold zeroAt heldAs
      split
      · simp only [‹(node x.plan w).ring = _›, Vec.zero]
        rw [((held_has X lt tx).2 _ ‹_›).2.1]
      · rename_i nz
        split
        exacts [(nz _ ‹_›).elim, rfl]
    rw [z, has_zero (ha lt t), q, if_neg (by simp), F.drawn w lt r i d tx]
    exact allDrawn_eq d
  · rw [Glass.bent, (Mirror.bent_drawn ..).2 d] at l'; exact l'.elim
  · rw [Glass.bent, (Mirror.bent_drawn ..).2 d'] at l; exact l.elim
  simp only [Glass.bent, Mirror.bent_node lt] at l l' f f' q q'
  obtain ⟨fx, ex⟩ := F.sums w lt l' tx
  have op : operands (Mirror.bentNode false x.plan.publics.val.length (node x.plan w)).op = operands (node x.plan w).op :=
    Mirror.bent_node lt ▸ Mirror.bent_operands lt
  have N := hP.framed.nodes w lt
  rw [q, q', ex, linear_congr (n := Mirror.bentNode true _ _) (u' := b.mem.publics) (u := x.mem.publics) (fun _ _ => rfl) fun p hp =>
    b3 ▸ (sp p (coefficient_lt N hp)).1]
  refine linear_add N two l' (no w lt) (fun u hu => ?_) fun p hp => ?_
  · have lu := Terms.before N u hu
    have tu := f.1 u (op ▸ hu)
    exact ⟨ih u lu tu (fx.1 u hu), ha (lu.trans lt) tu, hb (lu.trans lt) tu, fun n e =>
      let ⟨c1, c2, c3⟩ := (held_has X (lu.trans lt) (fx.1 u hu)).2 n e; ⟨_, c1, c2.symm ▸ c3⟩⟩
  · have lp := coefficient_lt N hp
    obtain ⟨-, s2, s3⟩ := sp p lp
    refine ⟨fun e => e ▸ ((X.publics.at lp (not_picks (by simp [e]))).has (fx.2 p hp)).2, fun ⟨u, e⟩ => a3 ▸ s2 (a3 ▸ f.2 _ ?_), fun pk => ?_⟩
    · simp [Mirror.bentNode, bentOp, e, coefficients, Mirror.word_val (show p ≤ Usize.max by omega),
        Mirror.word_val (show p + x.plan.publics.val.length ≤ Usize.max by omega)]
    · obtain ⟨l, u, e, rfl⟩ : ∃ l u, (node x.plan w).op = .Pick l u ∧ u.val = p := by
        have N := N.2.2.2.2
        generalize (node x.plan w).op = o at N hp
        cases o <;> simp only [coefficients, List.mem_singleton, List.not_mem_nil] at hp <;> subst hp
        exacts [absurd pk N.2.2.1.2.2.2, absurd pk N.2.2.1.2.2.2, ⟨_, _, rfl, rfl⟩]
      rw [a3, s3 (a3 ▸ f.2 _ (by simp [Mirror.bentNode, bentOp, e, coefficients])), if_pos]
      rcases X.publics.any lp with q | ⟨-, _, -, -, q⟩
      · obtain ⟨_, -, q, -⟩ := (pk.2 ▸ q).residue (fx.2 _ hp)
        exact absurd q (O.picks _ (node_eq lt ▸ List.getElem_mem lt) l u e _)
      · exact ⟨_, q⟩

end Refine.SeedEngineFirm.Honest.Rows
