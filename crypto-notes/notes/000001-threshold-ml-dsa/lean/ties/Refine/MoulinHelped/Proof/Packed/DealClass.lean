import Refine.MoulinHelped.Proof.Deal.Rows
import Refine.MoulinHelped.Proof.Packed.DealEval
import Refine.MoulinHelped.Proof.Packed.DealMath
import Refine.MoulinHelped.Proof.Packed.Weights
open Refine.Moulin
/-! # dealing.rs: the dealings of one class, and of all classes -/
noncomputable section
namespace Refine.Helped.Packed
open Rust hiding le span_loop slice_eq array_eq
open Classical Finset Shared.Games Moulin.Proof Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_core moulin_majority
open Aeneas.Std.ControlFlow
open Moulin.Engine (nth)
open Refine.Helped.Audit (Tab Is tab_slice tab_vec)
open Refine.Helped.Pk (weightG)
variable {F : Type} {I : field.Scalar F} {q : ℕ} [Fact q.Prime] {L : Laws I q}

/-- The value of dealing g at the point x: the values of its nodes, weighed at x. R holds the rows of count values each. -/
def polyAt (R : ℕ → ZMod q) (count me m o : ℕ) (pts : List ℕ) (g : ℕ) (x : ZMod q) : ZMod q :=
  let nd := nodesAt me (g % m) m o
  ∑ a ∈ range nd.length, weightG (nd.map fun j => (pts.getD j 0 : ZMod q)) a x * R (count * nd.getD a 0 + g)
/-- The rows after the dealings: the dealer's own row and the told rows hold the polynomial's value, less what they held. -/
def dealtRow (R : ℕ → ZMod q) (count me m o : ℕ) (pts : List ℕ) (n : ℕ) : ZMod q :=
  if n / count = me ∨ tells me (n / count) (n % count) m o then polyAt R count me m o pts (n % count) (pts.getD (n / count) 0) - R n else R n

theorem tells_mod (i j g m o : ℕ) : tells i j (g % m) m o ↔ tells i j g m o := by
  unfold tells rank Pk.turnPlace; rw [Nat.mod_mod]

theorem points_spec (all : Slice U8) (positions : Slice Usize) (h : ∀ p ∈ nats positions.val, p < all.val.length) :
    packed.dealing.points I all positions ⦃ r => Tab (Is L) (show alloc.vec.Vec F from r).val positions.val.length
      (fun k => ((nats all.val).getD ((nats positions.val).getD k 0) 0 : ZMod q)) ⦄ := by
  unfold packed.dealing.points packed.dealing.points_loop
  refine index_loop _ (fun p (r : alloc.vec.Vec F) => Tab (Is L) r.val p (fun k => ((nats all.val).getD ((nats positions.val).getD k 0) 0 : ZMod q)))
    _ _ _ _ (by simp) (by simpa [alloc.vec.Vec.with_capacity] using Tab.nil _) ?_ ?_
  · intro p it it' r hp e J
    have hp : p.val < positions.val.length := by simpa using hp
    have := J.1
    simp only [packed.dealing.points_loop.body, e, bind_tc_ok]
    step as ⟨i, ei⟩
    have hi : i.val < all.val.length := h _ (by simp [nats]; exact ⟨_, ei ▸ List.getElem_mem hp, rfl⟩)
    step as ⟨y, ey⟩
    simp only [Std.lift, bind_tc_ok]
    refine spec_bind (small_u8 L y) fun x hx => ?_
    step as ⟨r', er'⟩
    have v : L.val x = ((nats all.val).getD ((nats positions.val).getD p.val 0) 0 : ZMod q) := by
      rw [hx.2, show (nats positions.val).getD p.val 0 = i.val by rw [List.getD_eq_getElem _ _ (by simpa [nats] using hp)]; simp [nats, ei],
        show (nats all.val).getD i.val 0 = y.val by rw [List.getD_eq_getElem _ _ (by simpa [nats] using hi)]; simp [nats, ey]]
    exact ⟨_, rfl, by rw [er']; exact J.push ⟨hx.1, v⟩⟩
  · intro it it' r e J
    simp only [packed.dealing.points_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simpa using J⟩

theorem roles_spec (me c m o : Usize) (hm : 0 < m.val) (hme : me.val ≤ m.val) (hx : m.val + m.val ≤ Usize.max) :
    packed.dealing.roles me c m o ⦃ r => nats r.1.val = nodesAt me.val c.val m.val o.val ∧ nats r.2.val = targetsAt me.val c.val m.val o.val ⦄ := by
  unfold packed.dealing.roles packed.dealing.roles_loop
  refine index_loop _ (fun p (r : alloc.vec.Vec Usize × alloc.vec.Vec Usize) => nats r.1.val = (List.range p).filter (fun j => j ≠ me.val ∧ ¬ tells me.val j c.val m.val o.val) ∧
    nats r.2.val = (List.range p).filter (fun j => j = me.val ∨ tells me.val j c.val m.val o.val)) _ _ _ _ (by simp) (by simp [nats]) ?_ ?_
  · rintro p it it' ⟨a, b⟩ hp e ⟨J1, J2⟩
    have la : a.val.length ≤ p.val := by have := congrArg List.length J1; simp [nats] at this; have := List.length_filter_le (p := fun j => decide (j ≠ me.val ∧ ¬ tells me.val j c.val m.val o.val)) (List.range p.val); simp at this; omega
    have lb : b.val.length ≤ p.val := by have := congrArg List.length J2; simp [nats] at this; have := List.length_filter_le (p := fun j => decide (j = me.val ∨ tells me.val j c.val m.val o.val)) (List.range p.val); simp at this; omega
    have hp : p.val < m.val := hp
    simp only [packed.dealing.roles_loop.body, e, bind_tc_ok]
    show (if p = me then _ else _) ⦃ _ ⦄
    split
    · rename_i hpe
      step as ⟨b', eb'⟩
      refine ⟨_, rfl, ?_, ?_⟩ <;> simp only [List.range_succ, List.filter_append, nats] at *
      · rw [J1]; simp [hpe]
      · rw [eb', List.map_append, J2]; simp [hpe]
    · rename_i hpe
      have ne : p.val ≠ me.val := fun c' => hpe (UScalar.eq_of_val_eq c')
      refine spec_bind (tells_spec me p c m o hm (by omega) (by omega)) fun tb htb => ?_
      split
      · step as ⟨b', eb'⟩
        refine ⟨_, rfl, ?_, ?_⟩ <;> simp only [List.range_succ, List.filter_append, nats] at *
        · rw [J1]; simp [ne, htb.1 ‹_›]
        · rw [eb', List.map_append, J2]; simp [htb.1 ‹_›]
      · step as ⟨a', ea'⟩
        have nt : ¬ tells me.val p.val c.val m.val o.val := fun c' => ‹¬ tb = true› (htb.2 c')
        refine ⟨_, rfl, ?_, ?_⟩ <;> simp only [List.range_succ, List.filter_append, nats] at *
        · rw [ea', List.map_append, J1]; simp [ne, nt]
        · rw [J2]; simp [ne, nt]
  · rintro it it' ⟨a, b⟩ e ⟨J1, J2⟩
    simp only [packed.dealing.roles_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, J1, J2⟩

theorem weights_tab {nodes targets : Slice F} {K T : ℕ} {np tp : ℕ → ZMod q} (hn : Tab (Is L) nodes.val K np) (ht : Tab (Is L) targets.val T tp)
    (cnt : Usize) (hc : cnt.val = K) :
    packed.layout.weights I nodes cnt targets ⦃ r => r.val.length = T ∧
      ∀ t (h : t < r.val.length), Tab (Is L) r.val[t].val K (fun a => weightG ((List.range K).map np) a (tp t)) ⦄ := by
  have gn : Goods L nodes.val := fun x hx => by obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx; exact (hn.2 i hi).1
  have gt : Goods L targets.val := fun x hx => by obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx; exact (ht.2 i hi).1
  have vn : nodes.val.map L.val = (List.range K).map np := List.ext_getElem (by simp [hn.1]) fun i h1 h2 => by simpa using (hn.2 i (by simpa using h1)).2
  refine spec_mono (weights_spec L nodes cnt targets gn gt (by rw [hc, hn.1])) fun r ⟨g, e⟩ => ?_
  have lr : r.val.length = T := by simpa [ht.1] using congrArg List.length e
  refine ⟨lr, fun t h => ?_⟩
  have ht' : t < targets.val.length := by rw [ht.1]; exact lr ▸ h
  have et := congrArg (·[t]?) e
  simp only [List.getElem?_map, List.getElem?_eq_getElem h, List.getElem?_eq_getElem ht', Option.map_some, Option.some.injEq,
    (ht.2 t ht').2, hc, vn] at et
  have lt : r.val[t].val.length = K := by simpa using congrArg List.length et
  refine ⟨lt, fun a ha => ⟨g _ (List.getElem_mem _) _ (List.getElem_mem _), ?_⟩⟩
  have := congrArg (·[a]?) et
  simp only [List.getElem?_map, List.getElem?_eq_getElem ha, List.getElem?_range (lt ▸ ha), Option.map_some, Option.some.injEq] at this
  exact this

theorem tab_put {α β : Type} {R : α → β → Prop} {l s : List α} {n k a : ℕ} {f g : ℕ → β} (h : Tab R l n f) (hs : Tab R s k g) (ha : a + k ≤ n) :
    Tab R (l.setSlice! a s) n (fun i => if a ≤ i ∧ i < a + k then g (i - a) else f i) := by
  have ll := h.1; have ls := hs.1
  refine ⟨by simp [ll], fun i hi => ?_⟩
  have hi' : i < n := by simpa [ll] using hi
  dsimp only
  split
  · rw [List.getElem_setSlice!_middle _ _ _ _ (by rw [ls, ll]; omega)]; exact hs.2 _ (by omega)
  · rw [List.getElem_setSlice!_same _ _ _ _ (by rw [ls]; omega)]; exact h.2 i (by omega)
/-- The dealings of class c: each dealing g with g mod m = c, from the rows S whose columns of the class hold R0. -/
theorem deal_class_spec (rows extra : Slice F) (all : Slice U8) (at' : Slice F) (nodes targets : alloc.vec.Vec Usize) (c count first : Usize)
    (me o : ℕ) {S R0 X atv : ℕ → ZMod q} (hm : 0 < all.val.length) (hm2 : all.val.length ≤ 256) (hc : c.val < all.val.length) (hcnt : 0 < count.val)
    (hme : me ≤ all.val.length) (hf : first.val ≤ count.val)
    (hnodes : nats nodes.val = nodesAt me c.val all.val.length o) (htargets : nats targets.val = targetsAt me c.val all.val.length o)
    (hr : Tab (Is L) rows.val (count.val * all.val.length) S) (hS : ∀ n < count.val * all.val.length, n % count.val % all.val.length = c.val → S n = R0 n)
    (hx : Tab (Is L) extra.val (at'.val.length * first.val) X) (hat : Tab (Is L) at'.val at'.val.length atv)
    (hb : count.val * all.val.length + count.val ≤ Usize.max) (hb2 : at'.val.length * first.val + at'.val.length ≤ Usize.max) (hat2 : at'.val.length ≤ 256) :
    let m := all.val.length; let pts := nats all.val
    packed.dealing.deal_class I rows extra all at' (nodes, targets) (Array.make 3#usize [c, count, first]) ⦃ r =>
      Tab (Is L) r.1.val (count.val * m) (fun n => if n % count.val % m = c.val then dealtRow R0 count.val me m o pts n else S n) ∧
      Tab (Is L) r.2.val (at'.val.length * first.val) (fun e => if e / at'.val.length % m = c.val then
        polyAt R0 count.val me m o pts (e / at'.val.length) (atv (e % at'.val.length)) else X e) ⦄ := by
  intro m pts
  have lr := hr.1; have lx := hx.1
  have umax : Usize.max ≥ 2 ^ 32 - 1 := by scalar_tac
  set atl := at'.val.length with eatl
  set T := targets.val.length with eT
  set K := nodes.val.length with eK
  have lT : T ≤ m := by have := congrArg List.length htargets; simp [nats] at this; show targets.val.length ≤ m; rw [this]; exact (List.length_filter_le _ _).trans (by simp [m])
  have lK : K ≤ m := by have := congrArg List.length hnodes; simp [nats] at this; show nodes.val.length ≤ m; rw [this]; exact (List.length_filter_le _ _).trans (by simp [m])
  unfold packed.dealing.deal_class
  have a0 : Array.index_usize (Array.make 3#usize [c, count, first]) 0#usize = ok c := rfl
  have a1 : Array.index_usize (Array.make 3#usize [c, count, first]) 1#usize = ok count := rfl
  have a2 : Array.index_usize (Array.make 3#usize [c, count, first]) 2#usize = ok first := rfl
  rw [a0, bind_tc_ok, a1, bind_tc_ok, a2, bind_tc_ok]
  show (do
    let targets1 ← packed.dealing.points I all targets.deref
    let targets2 ← alloc.vec.Vec.extend_from_slice I.coremarkerCopyInst.cloneInst targets1 at'
    let v2 ← packed.dealing.points I all nodes.deref
    let weights ← packed.layout.weights I v2.deref nodes.len targets2.deref
    let i1 ← count + all.len
    let i2 ← i1 - 1#usize
    let i3 ← i2 - c
    let i4 ← i3 / all.len
    packed.dealing.deal_class_loop I ⟨0#usize, i4⟩ rows extra at' nodes targets c count first all.len weights) ⦃ _ ⦄
  have inT (k) (h : k < T) : (nats targets.val).getD k 0 < m := by
    have : (nats targets.val).getD k 0 ∈ targetsAt me c.val m o := by
      rw [← htargets, List.getD_eq_getElem _ _ (by simpa [nats] using h)]; exact List.getElem_mem _
    simp [targetsAt] at this; exact this.1
  have inK (k) (h : k < K) : (nats nodes.val).getD k 0 < m := by
    have : (nats nodes.val).getD k 0 ∈ nodesAt me c.val m o := by
      rw [← hnodes, List.getD_eq_getElem _ _ (by simpa [nats] using h)]; exact List.getElem_mem _
    simp [nodesAt] at this; exact this.1
  refine spec_bind (points_spec (L := L) all targets.deref (fun p hp => by
    rw [deref_val] at hp; obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hp; have := inT k (by simpa [nats] using hk)
    rwa [List.getD_eq_getElem _ _ hk] at this)) fun tv htv => ?_
  rw [deref_val] at htv
  refine spec_bind (extend_spec' _ (fun _ => L.clone _) tv at' (by rw [htv.1]; omega)) fun t2 ht2 => ?_
  have tt : Tab (Is L) t2.val (T + atl) (fun t => if t < T then ((pts.getD ((nats targets.val).getD t 0) 0 : ℕ) : ZMod q) else atv (t - T)) := by
    rw [ht2]
    exact (htv.congr fun k hk => by rw [if_pos hk]).append (hat.congr fun k hk => by rw [if_neg (by omega), Nat.add_sub_cancel_left])
  refine spec_bind (points_spec (L := L) all nodes.deref (fun p hp => by
    rw [deref_val] at hp; obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hp; have := inK k (by simpa [nats] using hk)
    rwa [List.getD_eq_getElem _ _ hk] at this)) fun nv hnv => ?_
  rw [deref_val] at hnv
  refine spec_bind (weights_tab (L := L) hnv.deref tt.deref nodes.len (by simp [K])) fun W ⟨lW, hW⟩ => ?_
  set np : ℕ → ZMod q := fun k => ((pts.getD ((nats nodes.val).getD k 0) 0 : ℕ) : ZMod q) with enp
  set tp : ℕ → ZMod q := fun t => if t < T then ((pts.getD ((nats targets.val).getD t 0) 0 : ℕ) : ZMod q) else atv (t - T) with etp
  have nodup_t : (nats targets.val).Nodup := by rw [htargets]; exact List.nodup_range.filter _
  have ml : m * 1 ≤ count.val * m := by nlinarith
  step as ⟨i1, e1⟩
  step as ⟨i2, e2⟩
  step as ⟨i3, e3⟩
  step as ⟨i4, e4⟩
  have e4 : i4.val = (count.val + m - 1 - c.val) / m := by rw [e4, e3, e2, e1]; simp [m]
  -- the rows of a dealing, up to class p
  let cur (p n : ℕ) : ZMod q := if n % count.val % m = c.val ∧ n % count.val / m < p then dealtRow R0 count.val me m o pts n else S n
  let curX (p e : ℕ) : ZMod q := if e / atl % m = c.val ∧ e / atl / m < p then polyAt R0 count.val me m o pts (e / atl) (atv (e % atl)) else X e
  have cur_out (p n : ℕ) (hn : n < count.val * m) (h : n % count.val % m = c.val) (hp : p ≤ n % count.val / m) : cur p n = R0 n := by
    simp only [cur]; rw [if_neg (by omega)]
    exact hS n hn h
  have dm (g : ℕ) : g % m = c.val → g = c.val + m * (g / m) := fun h => by have := Nat.div_add_mod g m; omega
  unfold packed.dealing.deal_class_loop
  refine index_loop _ (fun p (z : Slice F × Slice F) => Tab (Is L) z.1.val (count.val * m) (cur p) ∧ Tab (Is L) z.2.val (atl * first.val) (curX p))
    _ _ _ _ (by simp) ⟨hr.congr fun n _ => by simp [cur], hx.congr fun e _ => by simp [curX]⟩ ?_ ?_
  · rintro p it it' ⟨rw, ex⟩ hp e ⟨J1, J2⟩
    have hp : p.val < (count.val + m - 1 - c.val) / m := by rw [← e4]; exact hp
    have lg : c.val + m * p.val < count.val := by
      have h6 := (Nat.le_div_iff_mul_le (show 0 < m by omega)).1 (Nat.succ_le_of_lt hp)
      rw [Nat.succ_eq_add_one, Nat.add_mul, one_mul, Nat.mul_comm] at h6
      omega
    have lj1 := J1.1; have lj2 := J2.1
    simp only [packed.dealing.deal_class_loop.body, e, bind_tc_ok]
    step as ⟨i, ei⟩
    step as ⟨g, eg⟩
    have eg' : g.val = c.val + m * p.val := by rw [eg, ei]; simp [m]
    have gm : g.val % m = c.val := by rw [eg', Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hc]
    have gd : g.val / m = p.val := by rw [eg', Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hc, zero_add]
    have hg : g.val < count.val := by omega
    -- the block of extra values
    refine spec_bind (Pₘ := fun (a : Array Usize 2#usize) => (a.val[0]!).val = (if g.val < first.val then atl * g.val else 0) ∧
      (a.val[1]!).val = (if g.val < first.val then atl * g.val + atl else 0)) ?_ ?_
    · split
      · rename_i hgf
        have hgf' : g.val < first.val := hgf
        have : atl * (g.val + 1) ≤ atl * first.val := Nat.mul_le_mul_left _ (by omega)
        step as ⟨x1, ex1⟩
        step as ⟨x2, ex2⟩
        step as ⟨x3, ex3⟩
        simp only [Array.make, if_pos hgf']
        refine ⟨by simp [ex1, atl], by simp [ex3, ex2, atl]; ring⟩
      · rename_i hgf
        simp [Array.repeat, show ¬ g.val < first.val from hgf]
    intro a ⟨ea0, ea1⟩
    step as ⟨a1, ha1⟩
    step as ⟨b1, hb1⟩
    have va1 : a1.val = (if g.val < first.val then atl * g.val else 0) := by rw [← ea0, ha1]; simp
    have vb1 : b1.val = (if g.val < first.val then atl * g.val + atl else 0) := by rw [← ea1, hb1]; simp
    have lb : b1.val ≤ ex.val.length := by
      rw [vb1, lj2]; split
      · have : atl * (g.val + 1) ≤ atl * first.val := Nat.mul_le_mul_left _ (by omega)
        rw [Nat.mul_succ] at this; exact this
      · exact Nat.zero_le _
    have ab : a1.val ≤ b1.val := by rw [va1, vb1]; split <;> omega
    step as ⟨s1, back, hs1, hs2, hback⟩
    have ls1 : s1.val.length = b1.val - a1.val := by simpa using hs2
    have nk : ∀ a ∈ nats nodes.val, a < m := fun a ha => by rw [hnodes] at ha; simp [nodesAt] at ha; exact ha.1
    have tk : ∀ a ∈ nats targets.val, a < m := fun a ha => by rw [htargets] at ha; simp [targetsAt] at ha; exact ha.1
    have inN (x) (hx : x < m) : count.val * x + g.val < count.val * m := by
      have : count.val * (x + 1) ≤ count.val * m := Nat.mul_le_mul_left _ hx; rw [Nat.mul_succ] at this; omega
    have hd : b1.val - a1.val ≤ atl := by rw [va1, vb1]; split <;> omega
    have ev := evaluate_spec rw count g nodes targets W.deref s1 (R := cur p.val) (N := count.val * m) J1
      (w := fun t a => weightG ((List.range K).map np) a (tp t)) (fun t ht => by simp only [deref_val] at ht ⊢; exact hW t ht)
      (by rw [deref_val, lW, ls1]; omega) (by omega) (fun a ha => inN a (nk a ha)) (fun a ha => inN a (tk a ha)) nodup_t hcnt hg
    refine spec_bind ev ?_
    rintro ⟨r1, r2⟩ ⟨h1, h2⟩
    show (ok (cont (it', r1, back r2)) : Result _) ⦃ _ ⦄
    -- the column of dealing g holds R0
    have col (a) (ha : a < K) : cur p.val (count.val * (nats nodes.val).getD a 0 + g.val) = R0 (count.val * (nats nodes.val).getD a 0 + g.val) := by
      have x1 : (nats nodes.val).getD a 0 < m := nk _ (by rw [List.getD_eq_getElem _ _ (by simpa [nats] using ha)]; exact List.getElem_mem _)
      have md : (count.val * (nats nodes.val).getD a 0 + g.val) % count.val = g.val := by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hg]
      exact cur_out _ _ (inN _ x1) (by rw [md, gm]) (by rw [md, gd])
    have poly (x : ZMod q) : ∑ a ∈ range K, weightG ((List.range K).map np) a x * cur p.val (count.val * (nats nodes.val).getD a 0 + g.val) =
        polyAt R0 count.val me m o pts g.val x := by
      unfold polyAt
      rw [gm, ← hnodes]
      have lk : (nats nodes.val).length = K := by simp [nats, K]
      have lists : (nats nodes.val).map (fun j => ((pts.getD j 0 : ℕ) : ZMod q)) = (List.range K).map np :=
        List.ext_getElem (by simp [lk]) fun i h1 h2 => by
          simp [np, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show i < (nats nodes.val).length by simpa using h1)]
      dsimp only
      rw [lists, lk]
      exact sum_congr rfl fun a ha => by rw [col a (mem_range.1 ha)]
    have tm (j : ℕ) : j ∈ nats targets.val ↔ j < m ∧ (j = me ∨ tells me j g.val m o) := by
      rw [htargets, ← tells_mod _ _ g.val, gm]; simp [targetsAt, m]
    have mem_t (t) (ht : t < T) : (nats targets.val).getD t 0 ∈ nats targets.val := by
      rw [List.getD_eq_getElem _ _ (by simpa [nats] using ht)]; exact List.getElem_mem _
    refine ⟨_, rfl, h1.congr fun n hn => ?_, ?_⟩
    · have dmn := Nat.div_add_mod n count.val
      by_cases hx : ∃ t < T, count.val * (nats targets.val).getD t 0 + g.val = n
      · obtain ⟨t, ht, hn'⟩ := hx
        rw [if_pos ⟨t, ht, hn'⟩]
        have nr : n % count.val = g.val := by rw [← hn', Nat.mul_add_mod, Nat.mod_eq_of_lt hg]
        have nq : n / count.val = (nats targets.val).getD t 0 := by
          rw [← hn', Nat.mul_add_div hcnt, Nat.div_eq_of_lt hg, add_zero]
        have ix : (nats targets.val).idxOf ((n - g.val) / count.val) = t := by
          rw [← hn', Nat.add_sub_cancel, Nat.mul_div_cancel_left _ hcnt, List.getD_eq_getElem _ _ (by simpa [nats] using ht)]
          exact nodup_t.idxOf_getElem _ _
        have jt := (tm _).1 (mem_t t ht)
        simp only [ix]
        rw [poly, cur_out p.val n hn (by rw [nr, gm]) (by rw [nr, gd])]
        simp only [cur]
        rw [if_pos ⟨by rw [nr, gm], by rw [nr, gd]; omega⟩, dealtRow, nq, nr, if_pos jt.2]
        simp only [etp, if_pos ht]
      · rw [if_neg hx]
        by_cases hg' : n % count.val = g.val
        · have cq : n / count.val < m := by
            have : count.val * (n / count.val) < count.val * m := by omega
            exact Nat.lt_of_mul_lt_mul_left this
          have nt : ¬ (n / count.val = me ∨ tells me (n / count.val) g.val m o) := fun c' => by
            obtain ⟨t, ht, et⟩ := List.getElem_of_mem ((tm _).2 ⟨cq, c'⟩)
            exact hx ⟨t, by simpa [nats] using ht, by rw [List.getD_eq_getElem _ _ ht, et]; omega⟩
          rw [cur_out p.val n hn (by rw [hg', gm]) (by rw [hg', gd])]
          simp only [cur]
          rw [if_pos ⟨by rw [hg', gm], by rw [hg', gd]; omega⟩, dealtRow, hg', if_neg nt]
        · simp only [cur]
          congr 1
          refine propext ⟨fun ⟨a, b⟩ => ⟨a, by omega⟩, fun ⟨a, b⟩ => ⟨a, ?_⟩⟩
          by_contra c'
          exact hg' (by rw [dm _ a, show n % count.val / m = p.val by omega, eg'])
    · rw [hback, Slice.setSlice!_val]
      have put := tab_put J2 h2 (a := a1.val) (by rw [ls1]; have := lb; rw [lj2] at this; omega)
      refine put.congr fun e he => ?_
      rw [ls1]
      by_cases hb : g.val < first.val
      · rw [va1, vb1, if_pos hb, if_pos hb] at *
        have hz : 0 < atl := by
          rcases Nat.eq_zero_or_pos atl with z | z
          · exfalso; simp [z] at he
          · exact z
        have blk : (atl * g.val ≤ e ∧ e < atl * g.val + (atl * g.val + atl - atl * g.val)) ↔ e / atl = g.val := by
          rw [show atl * g.val + atl - atl * g.val = atl by omega]
          constructor
          · rintro ⟨h1, h2⟩
            exact Nat.div_eq_of_lt_le (by rw [Nat.mul_comm]; exact h1) (by rw [Nat.succ_mul, Nat.mul_comm]; exact h2)
          · intro h; have := Nat.div_add_mod e atl; have := Nat.mod_lt e hz; rw [h] at *; omega
        by_cases hin : atl * g.val ≤ e ∧ e < atl * g.val + (atl * g.val + atl - atl * g.val)
        · rw [if_pos hin]
          have eq1 := blk.1 hin
          have eq2 : e % atl = e - atl * g.val := by have := Nat.div_add_mod e atl; rw [eq1] at this; omega
          dsimp only
          rw [poly]
          simp only [curX]
          rw [if_pos ⟨by rw [eq1, gm], by rw [eq1, gd]; omega⟩, eq1, eq2]
          simp only [etp]
          rw [if_neg (show ¬ targets.val.length + (e - atl * g.val) < T by omega), show targets.val.length + (e - atl * g.val) - T = e - atl * g.val by omega]
        · rw [if_neg hin]
          simp only [curX]
          congr 1
          refine propext ⟨fun ⟨a, b⟩ => ⟨a, by omega⟩, fun ⟨a, b⟩ => ⟨a, ?_⟩⟩
          by_contra c'
          exact hin (blk.2 (by rw [dm _ a, show e / atl / m = p.val by omega, eg']))
      · rw [va1, vb1, if_neg hb, if_neg hb] at *
        rw [if_neg (by omega)]
        simp only [curX]
        congr 1
        refine propext ⟨fun ⟨a, b⟩ => ⟨a, by omega⟩, fun ⟨a, b⟩ => ⟨a, ?_⟩⟩
        by_contra c'
        have h7 : e / atl = g.val := by rw [dm _ a, show e / atl / m = p.val by omega, eg']
        have : e / atl < first.val := by
          rcases Nat.eq_zero_or_pos atl with z | z
          · simp [z] at he
          · exact (Nat.div_lt_iff_lt_mul z).2 (by rw [Nat.mul_comm]; exact he)
        omega
  · rintro it it' ⟨rw, ex⟩ e ⟨J1, J2⟩
    simp only [packed.dealing.deal_class_loop.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, J1.congr fun n hn => ?_, J2.congr fun e he => ?_⟩
    · simp only [cur, e4]
      by_cases hA : n % count.val % m = c.val
      · have hlt : n % count.val / m < (count.val + m - 1 - c.val) / m := by
          have := Nat.mod_lt n hcnt; have := dm _ hA
          have hk : (n % count.val / m + 1) * m ≤ count.val + m - 1 - c.val := by rw [Nat.add_mul, one_mul, Nat.mul_comm]; omega
          exact Nat.lt_of_succ_le ((Nat.le_div_iff_mul_le (by omega)).2 hk)
        rw [if_pos hA, if_pos ⟨hA, hlt⟩]
      · rw [if_neg hA, if_neg fun c' => hA c'.1]
    · simp only [curX, e4]
      by_cases hA : e / atl % m = c.val
      · have hlt : e / atl / m < (count.val + m - 1 - c.val) / m := by
          have : e / atl < first.val := by
            rcases Nat.eq_zero_or_pos atl with z | z
            · simp [z] at he
            · exact (Nat.div_lt_iff_lt_mul z).2 (by rw [Nat.mul_comm]; exact he)
          have := dm _ hA
          have hk : (e / atl / m + 1) * m ≤ count.val + m - 1 - c.val := by rw [Nat.add_mul, one_mul, Nat.mul_comm]; omega
          exact Nat.lt_of_succ_le ((Nat.le_div_iff_mul_le (by omega)).2 hk)
        rw [if_pos hA, if_pos ⟨hA, hlt⟩]
      · rw [if_neg hA, if_neg fun c' => hA c'.1]

/-- All classes: every dealing's values at its targets and at the points at. -/
theorem classes_spec (at' : Slice F) (first o count m me : Usize) (all : alloc.vec.Vec U8) (rows extra : alloc.vec.Vec F)
    {R0 X atv : ℕ → ZMod q} (hm : 0 < m.val) (hma : all.val.length = m.val) (hm2 : m.val ≤ 256) (hcnt : 0 < count.val)
    (hme : me.val ≤ m.val) (hf : first.val ≤ count.val)
    (hr : Tab (Is L) rows.val (count.val * m.val) R0) (hx : Tab (Is L) extra.val (at'.val.length * first.val) X)
    (hat : Tab (Is L) at'.val at'.val.length atv) (hb : count.val * m.val + count.val ≤ Usize.max)
    (hb2 : at'.val.length * first.val + at'.val.length ≤ Usize.max) (hat2 : at'.val.length ≤ 256) (hx2 : m.val + m.val ≤ Usize.max) :
    packed.dealing.deal_loop0 I ⟨0#usize, m⟩ at' first o count m me all rows extra ⦃ r =>
      Tab (Is L) (show alloc.vec.Vec F from r.1).val (count.val * m.val) (dealtRow R0 count.val me.val m.val o.val (nats all.val)) ∧
      Tab (Is L) (show alloc.vec.Vec F from r.2).val (at'.val.length * first.val)
        (fun e => polyAt R0 count.val me.val m.val o.val (nats all.val) (e / at'.val.length) (atv (e % at'.val.length))) ⦄ := by
  unfold packed.dealing.deal_loop0
  refine index_loop _ (fun p (z : alloc.vec.Vec F × alloc.vec.Vec F) =>
    Tab (Is L) z.1.val (count.val * m.val) (fun n => if n % count.val % m.val < p then dealtRow R0 count.val me.val m.val o.val (nats all.val) n else R0 n) ∧
    Tab (Is L) z.2.val (at'.val.length * first.val) (fun e => if e / at'.val.length % m.val < p then polyAt R0 count.val me.val m.val o.val (nats all.val) (e / at'.val.length) (atv (e % at'.val.length)) else X e))
    _ _ _ _ (by simp) ⟨hr.congr fun n _ => by simp, hx.congr fun e _ => by simp⟩ ?_ ?_
  · rintro p it it' ⟨rw, ex⟩ hp e ⟨J1, J2⟩
    have hp : p.val < m.val := hp
    simp only [packed.dealing.deal_loop0.body, e, bind_tc_ok, secret_deref_mut, Function.uncurry_apply_pair, Std.lift, alloc.vec.Vec.deref_mut]
    refine spec_bind (roles_spec me p m o hm hme hx2) fun rl ⟨r1, r2⟩ => ?_
    obtain ⟨nodes, targets⟩ := rl
    have cl := deal_class_spec (L := L) rw.slice ex.slice (alloc.vec.Vec.deref all) at' nodes targets p count first me.val o.val
      (S := fun n => if n % count.val % m.val < p.val then dealtRow R0 count.val me.val m.val o.val (nats all.val) n else R0 n) (R0 := R0)
      (X := fun e => if e / at'.val.length % m.val < p.val then polyAt R0 count.val me.val m.val o.val (nats all.val) (e / at'.val.length) (atv (e % at'.val.length)) else X e)
      (by simp [hma, hm]) (by simp [hma, hm2]) (by simp [hma, hp]) hcnt (by simp [hma, hme]) hf (by simpa [hma] using r1) (by simpa [hma] using r2)
      (by simp only [deref_val, hma]; exact J1) (fun n _ h => by simp only [deref_val, hma] at h; rw [if_neg (by omega)]) (by exact J2) hat
      (by simpa [hma] using hb) hb2 hat2
    refine spec_bind cl ?_
    rintro ⟨s3, s4⟩ ⟨h3, h4⟩
    refine ⟨_, rfl, ?_, ?_⟩
    · simp only [deref_val, hma] at h3 ⊢
      refine h3.congr fun n hn => ?_
      split_ifs <;> first | rfl | omega
    · simp only [deref_val, hma] at h4 ⊢
      refine h4.congr fun e he => ?_
      split_ifs <;> first | rfl | omega
  · rintro it it' ⟨rw, ex⟩ e ⟨J1, J2⟩
    simp only [packed.dealing.deal_loop0.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, J1.congr fun n hn => by rw [if_pos (Nat.mod_lt _ hm)], J2.congr fun e he => by rw [if_pos (Nat.mod_lt _ hm)]⟩

/-- The told values: the rows' values at the places that the dealer tells, in order. -/
theorem told_spec (o count m me top : Usize) (htop : top.val = m.val * count.val) (rows : alloc.vec.Vec F) {V : ℕ → ZMod q} (hr : Tab (Is L) rows.val (count.val * m.val) V)
    (hm : 0 < m.val) (hcnt : 0 < count.val) (hme : me.val + m.val ≤ Usize.max) (hx : m.val + m.val ≤ Usize.max) (hb : m.val * count.val ≤ Usize.max) :
    let P := fun n => tells me.val (n / count.val) (n % count.val) m.val o.val
    packed.dealing.deal_loop1 I ⟨0#usize, top⟩ o count m me rows (alloc.vec.Vec.new F) ⦃ r =>
      Goods L (show alloc.vec.Vec F from r).val ∧ (show alloc.vec.Vec F from r).val.map L.val = ((List.range (m.val * count.val)).filter P).map V ⦄ := by
  intro P
  unfold packed.dealing.deal_loop1
  refine index_loop _ (fun p (r : alloc.vec.Vec F) => Goods L r.val ∧ r.val.map L.val = ((List.range p).filter P).map V ∧ r.val.length ≤ p) _ _ _ _ (by simp)
    ⟨by simp [Goods], by simp, by simp⟩ ?_ ?_
  · rintro p it it' r hp e ⟨g, J, lr⟩
    have hp : p.val < m.val * count.val := htop ▸ hp
    simp only [packed.dealing.deal_loop1.body, e, bind_tc_ok]
    step as ⟨i, ei⟩
    step as ⟨i1, ei1⟩
    have iq : i.val < m.val := by rw [ei]; exact (Nat.div_lt_iff_lt_mul hcnt).2 hp
    refine spec_bind (tells_spec me i i1 m o hm hme (by omega)) fun b hb => ?_
    split
    · rename_i hbt
      have pt : P p.val := by simp only [P]; rw [← ei, ← ei1]; exact hb.1 hbt
      simp only [secret_deref, bind_tc_ok]
      refine spec_bind (tab_vec rows p hr (by rw [Nat.mul_comm]; exact hp)) fun x hx => ?_
      refine spec_bind (secret_push _ r x (by scalar_tac)) fun r' er => (spec_ok _).2 ⟨_, rfl, fun y hy => ?_, ?_, by simp [er]; omega⟩
      · rw [er] at hy; rcases List.mem_append.1 hy with h | h
        · exact g y h
        · rw [List.mem_singleton.1 h]; exact hx.1
      · rw [er, List.map_append, J, List.range_succ, List.filter_append]; simp [pt, hx.2]
    · rename_i hbt
      have pt : ¬ P p.val := by simp only [P]; rw [← ei, ← ei1]; exact fun c => hbt (hb.2 c)
      refine (spec_ok _).2 ⟨_, rfl, g, by rw [J, List.range_succ, List.filter_append]; simp [pt], by omega⟩
  · rintro it it' r e ⟨g, J, -⟩
    simp only [packed.dealing.deal_loop1.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, g, by rw [htop] at J; exact J⟩
end Refine.Helped.Packed
