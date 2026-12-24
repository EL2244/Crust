import Shamir.Protocol.OffsetsSource
import Shamir.Protocol.OffsetsTape
import Shamir.Protocol.OffsetsSupport
import Shamir.Protocol.Layout
import Rep3.Protocol.Paths
/-! Step 1 of the paper: every offset is a constant added to the hidden streams. -/
namespace Faest.Shamir.Off
open Rep3 hiding Proc Trace Net View Seed Protocol Action World Acts Env Setting Simulator joined allJoined
open List (finRange range)
variable {n : Nat}

theorem input_mem {S : Settings n} {inputs branch bits u} (h : .input bits u ∈ S.path inputs branch) : bits = inputBits inputs := by
  have rev (b) (op : Op n) (h : op ≠ .input bits u) : Op.input bits u ∉ reveal b op := by
    cases b <;> simp [reveal, Ne.symm h]
  have stage (before fresh m) : Op.input bits u ∉ S.stage before fresh m := by
    simp only [Settings.stage, List.mem_append, List.mem_cons, not_or]
    refine ⟨?_, nofun, ?_⟩
    · repeat' split
      all_goals simp [Settings.certify]
    · split
      · exact rev _ _ nofun
      · simp
  have key (before rest) : Op.input bits u ∉ S.opsFrom inputs before rest := by
    induction rest generalizing before with
    | nil => exact nofun
    | cons i rest ih =>
      simp only [Settings.opsFrom, List.mem_append, not_or]
      refine ⟨?_, ih _⟩
      cases i <;> simp [Settings.ops, Settings.certify, stage, rev]
  rcases List.mem_cons.1 h with e | e
  · cases e; rfl
  · exact absurd e (key _ _)

theorem opAt_cases (path : List (Op n)) (r) : (r < path.length ∧ opAt path r ∈ path) ∨ opAt path r = .take [] := by
  by_cases h : r < path.length
  · exact .inl ⟨h, by simp [opAt, h]⟩
  · exact .inr (by simp [opAt, List.getD, List.getElem?_eq_none (Nat.le_of_not_lt h)])

theorem read_map {ν} {keys : List (Key ν)} {key} (h : key ∈ keys) (f : Key ν → K) : readKey keys (keys.map f) key = f key := by
  have := List.idxOf_lt_length_of_mem h
  simp [readKey, h, List.getD, this]

section
variable {G : Committee n} {A : Step G} {inputs : Party → Nat} {F E : Full G} {r : Nat}

structure Link (A : Step G) (inputs : Party → Nat) (F E : Full G) (r : Nat) : Prop where
  good : A.Good E.corrupt inputs
  op : A.op = E.op r
  corrupt : F.corrupt = E.corrupt
  path : F.path = E.path
  sent : F.sent = E.sent
  tape : ∀ i id X t k p, G.Reads A.op id X t k p → (F.source r i).read id X t k p = (E.source r i).read id X t k p + A.delta id t k p
  bits : ∀ bits u, E.op r = .input bits u → bits = inputBits inputs
  input : ∀ a b, b < inputs a → (F.input (G.roles.owner a b) a).getD b false = ((E.input (G.roles.owner a b) a).getD b false ^^ A.x a b)

theorem inbox_dealing (F : Full G) {i j key} (hj : F.corrupt j = false) (hk : key ∈ G.keys (F.op r) j i)
    (hd : (∃ b k p, key = .deal b k p) ∨ ∃ a b p, key = .input a b p) : F.inbox r i j key = (F.source r j).dealing i key := by
  have nf : F.forces r i = false := by
    unfold Full.forces
    generalize F.op r = op at hk
    rcases hd with ⟨b, k, p, rfl⟩ | ⟨a, b, p, rfl⟩ <;> cases op <;> first | rfl | simp [Committee.keys] at hk
  simp only [Full.inbox, Full.message, Full.messageOf, hj, nf, Bool.false_eq_true, ite_false, Me.message]
  refine (read_map hk _).trans ?_
  generalize F.op r = op
  rcases hd with ⟨b, k, p, rfl⟩ | ⟨a, b, p, rfl⟩ <;> cases op <;> rfl

variable (l : Link A inputs F E r)
include l

theorem Link.opEq : F.op r = E.op r := congrArg (opAt · r) l.path

theorem Link.inbox_corrupt {j} (hj : E.corrupt j = true) (i key) : F.inbox r i j key = E.inbox r i j key := by
  simp only [Full.inbox, Full.message, Full.messageOf, l.corrupt, hj, ite_true, Full.got, l.opEq, l.sent, l.path]

theorem Link.court (j) : G.scheme.LawsFor (G.scheme.court j) := l.good.laws.forCourt j

theorem Link.beta_deal (h : ∀ bits u, E.op r ≠ .input bits u) (b k j) : A.beta b k j = sum (A.alpha b j k) := by
  rw [← l.op] at h
  unfold Step.beta
  split
  · rename_i e; exact absurd e (h _ _)
  · rfl

theorem Link.beta_input {bits u} (h : E.op r = .input bits u) (a : Party) (b) : A.beta b a (G.roles.owner a b) = .ofBool (A.x a b) := by
  rw [← l.op] at h
  simp [Step.beta, h, times]

omit l in
theorem not_input {op : Op n} {b} (hb : b < op.batches) : ∀ bits u, op ≠ .input bits u := by
  rintro _ _ rfl; cases hb

theorem Link.deal {b} (hb : b < (E.op r).batches) (j i k p) : (F.source r j).dealing i (.deal b k p) =
    (E.source r j).dealing i (.deal b k p) + (G.scheme.one A.H).scale (A.beta b k j) i p := by
  have hb' : b < A.op.batches := l.op ▸ hb
  refine Eq.trans ?_ (deal_shift l.good (s := E.source r j) (s' := F.source r j) rfl (l.tape j) (l.court j)
    (fun i p c => .share j i k p hb' c) _ i p)
  refine congrArg (fun v => (F.source r j).deal .big v b k i p) ?_
  show (F.source r j).read (.own j) .big b k 0 = (E.source r j).read (.own j) .big b k 0 + A.beta b k j
  rw [l.tape _ _ _ _ _ _ (.own j k hb'), l.beta_deal (not_input hb)]
  simp only [Step.delta, ite_true]

theorem Link.dealInput {bits u} (h : E.op r = .input bits u) {a b} (m : (a, b) ∈ bits) (i p) :
    (F.source r (G.roles.owner a b)).dealing i (.input a b p) =
    (E.source r (G.roles.owner a b)).dealing i (.input a b p) + (G.scheme.one A.H).scale (A.beta b a (G.roles.owner a b)) i p := by
  have lt : b < inputs a := by
    rw [l.bits _ _ h] at m; simpa [inputBits] using m
  refine Eq.trans ?_ (deal_shift l.good (s := E.source r _) (s' := F.source r _) rfl (l.tape _) (l.court _)
    (fun j p c => .input p (l.op.trans h) m c) _ i p)
  refine congrArg (fun v => (F.source r (G.roles.owner a b)).deal .F2 v b a i p) ?_
  show GF.ofBool ((F.input _ a).getD b false) = GF.ofBool ((E.input _ a).getD b false) + A.beta b a (G.roles.owner a b)
  rw [l.input a b lt, ofBool_xor, l.beta_input h]

theorem Link.notH {j} (hj : E.corrupt j = true) : A.H j = false := by
  cases e : A.H j
  · rfl
  · rw [l.good.honest j e] at hj; cases hj

/-- A member's share of an element that is dealt in this step. -/
theorem Link.received (hs : G.seeded = false) {b} (hb : b < (E.op r).batches) (i j) (k : Fin G.ν) (p) :
    (F.source r i).dealt .big j b k (fun p => F.inbox r i j (.deal b k p)) p =
      (E.source r i).dealt .big j b k (fun p => E.inbox r i j (.deal b k p)) p + (G.scheme.one A.H).scale (sum (A.alpha b j k)) i p := by
  have ni := not_input hb
  rw [← l.beta_deal ni]
  refine dealt_shift (s := E.source r i) (s' := F.source r i) rfl (l.tape i) (Subfield.proj_big _)
    (fun p c => .share j i k p (l.op ▸ hb) c) (fun c q => ?_) p
  cases hj : E.corrupt j
  · have mem : Key.deal b k q ∈ G.keys (E.op r) j i := by
      have : Key.deal b k q ∈ G.dealKeys (E.op r) j i := by
        have c' : G.scheme.court j i = true := c
        simp [Committee.dealKeys, hs, c', hb]
      generalize E.op r = op at this hb
      cases op <;> first | exact this | exact List.mem_append_left _ this | cases hb
    rw [inbox_dealing E hj mem (.inl ⟨_, _, _, rfl⟩), inbox_dealing F (l.corrupt ▸ hj) (l.opEq ▸ mem) (.inl ⟨_, _, _, rfl⟩)]
    exact l.deal hb ..
  · rw [l.inbox_corrupt hj, l.beta_deal ni, sum_zero fun i => alpha_out l.good (l.notH hj) .., Table.scale, times_zero]; grind

theorem Link.inputShare {bits u i a b} (h : E.op r = .input bits u) (m : (a, b) ∈ bits) (p) :
    (F.source r i).inputShare (F.inbox r i) a b p =
      (E.source r i).inputShare (E.inbox r i) a b p + (G.scheme.one A.H).scale (.ofBool (A.x a b)) i p := by
  have bm : Subfield.F2.proj (A.beta b a (G.roles.owner a b)) = A.beta b a (G.roles.owner a b) := by
    rw [l.beta_input h]; exact ofBool_mem _
  rw [← l.beta_input h]
  unfold Source.inputShare
  refine dealt_shift (s := E.source r i) (s' := F.source r i) rfl (l.tape i) bm (fun p c => .input p (l.op.trans h) m c) (fun c q => ?_) p
  cases hj : E.corrupt (G.roles.owner a b)
  · have mem : Key.input a b q ∈ G.keys (E.op r) (G.roles.owner a b) i := by
      have c' : G.scheme.court (G.roles.owner a b) i = true := c
      rw [h]
      simp only [Committee.keys, List.mem_flatMap, List.mem_filter, List.mem_map, List.mem_finRange, true_and]
      exact ⟨(a, b), ⟨m, by simp [c']⟩, q, rfl⟩
    rw [inbox_dealing E hj mem (.inr ⟨_, _, _, rfl⟩), inbox_dealing F (l.corrupt ▸ hj) (l.opEq ▸ mem) (.inr ⟨_, _, _, rfl⟩)]
    exact l.dealInput h m ..
  · have : A.x a b = false := by
      cases e : A.x a b
      · rfl
      · rw [(l.good.x a b e).2] at hj; cases hj
    rw [l.inbox_corrupt hj, l.beta_input h, this, Table.scale]
    show _ = _ + times _ 0
    rw [times_zero]; grind

theorem Link.dealing {i c key} (hc : E.corrupt c = true) (hk : key ∈ G.keys (E.op r) i c) :
    (F.source r i).dealing c key = (E.source r i).dealing c key := by
  have out (v p) : (G.scheme.one A.H).scale v c p = 0 := by
    simp only [Table.scale, (lawsH l.good).oneOutside c p (l.notH hc)]; rfl
  cases key with
  | deal b k p =>
    have : b < (E.op r).batches := by
      generalize E.op r = op at hk
      cases op <;> simp [Committee.keys, Committee.dealKeys] at hk <;> exact hk.2
    rw [l.deal this, out]; grind
  | input a b p =>
    have : ∃ bits u, E.op r = .input bits u ∧ (a, b) ∈ bits ∧ G.roles.owner a b = i := by
      generalize E.op r = op at hk
      cases op <;> simp [Committee.keys, Committee.dealKeys] at hk
      exact ⟨_, _, rfl, hk.1, hk.2.1⟩
    obtain ⟨bits, u, e, m, rfl⟩ := this
    rw [l.dealInput e m, out]; grind
  | _ => rfl

theorem Link.zero {i t p} (h : (E.op r).products[t]? = some p) (m : p.masked = true) :
    (F.source r i).zero p.field t = (E.source r i).zero p.field t + A.z t i :=
  zero_shift l.good (s := E.source r i) (s' := F.source r i) rfl (l.tape i) (l.op ▸ h) m

end

section
variable {G : Committee n} {A : Nat → Step G} {inputs : Party → Nat} {F E : Full G}

theorem pool_succ (F : Full G) (r i) : (F.state (r + 1) i).pool = (F.source r i).receive (F.op r).batches (F.state r i).pool (F.inbox r i) := by
  show ((F.me r i).update (F.op r) (F.inbox r i)).pool = _
  generalize F.inbox r i = inbox
  unfold Me.update
  split <;> rfl

theorem pool_shift (l : ∀ r, Link (A r) inputs F E r) (hs : G.seeded = false) (i r) {s b} (hr : s < r) (hb : b < (E.op s).batches) (j k) :
    (∀ p, (F.state r i).pool.share s b j k p = (E.state r i).pool.share s b j k p + (G.scheme.one (A s).H).scale (sum ((A s).alpha b j k)) i p) ∧
    (F.state r i).pool.plus s b j k = (E.state r i).pool.plus s b j k + (A s).alpha b j k i := by
  induction r with
  | zero => cases hr
  | succ r ih =>
    rw [pool_succ, pool_succ, (l r).opEq]
    by_cases e : s = r
    · subst e
      have c : s = s ∧ b < (E.op s).batches := ⟨rfl, hb⟩
      refine ⟨fun p => ?_, ?_⟩
      · exact (congrFun (ite_eq_left c) p).trans (((l s).received hs hb i j k p).trans (congrArg (· + _) (congrFun (ite_eq_left c) p).symm))
      · exact (ite_eq_left c).trans ((pad_shift (s := E.source s i) (s' := F.source s i) rfl ((l s).tape i) ((l s).op ▸ hb) j k).trans
          (congrArg (· + _) (ite_eq_left c).symm))
    · have c : ¬ (s = r ∧ b < (E.op r).batches) := fun x => e x.1
      obtain ⟨a, d⟩ := ih (by omega)
      exact ⟨fun p => (congrFun (ite_eq_right c) p).trans ((a p).trans (congrArg (· + _) (congrFun (ite_eq_right c) p).symm)),
        (ite_eq_right c).trans (d.trans (congrArg (· + _) (ite_eq_right c).symm))⟩

variable (l : ∀ r, Link (A r) inputs F E r) {B} (f : G.Fits B E.path) {o : Nat → Nat → Fin n → K} {H}
  (hH : ∀ r, (A r).H = H) (ho : ∀ r, (A r).o = o r)
  (ht : G.seeded = false → ∀ r t e j, (E.op r).draws[t]? = some e →
    pick e.2 ((E.op r).supply.origin t) r (fun s b a => (A s).target b a j) = e.2.proj (o r t j))
include l f hH ho ht

theorem double_shift {r i t e} (h : (E.op r).draws[t]? = some e) (p) :
    (F.me r i).shamirShare (E.op r) (F.inbox r i) e.2 t p =
      (E.me r i).shamirShare (E.op r) (E.inbox r i) e.2 t p + (G.scheme.one H).scale (sum (o r t)) i p := by
  have h' : (A r).op.draws[t]? = some e := (l r).op ▸ h
  cases hs : G.seeded
  · have a := pool_succ F r i
    rw [(l r).opEq] at a
    show (F.source r i).double ((F.source r i).receive (E.op r).batches (F.state r i).pool (F.inbox r i)) e.2 t p =
      (E.source r i).double ((E.source r i).receive (E.op r).batches (E.state r i).pool (E.inbox r i)) e.2 t p + _
    rw [← a, ← pool_succ E r i]
    simp only [Source.double, hs, Bool.false_eq_true, ite_false, Full.source, (l r).opEq]
    rw [sum_congr fun j => (ho r ▸ o_mem (l r).good h' j : e.2.proj (o r t j) = o r t j).symm,
      sum_congr fun j => (ht hs r t e j h).symm, sum, pick_total, Table.scale, pick_times, ← pick_add]
    refine pick_congr _ fun b hb g hg => ?_
    obtain ⟨_, d2, d3⟩ := f.dealt hs r t e h b hb g hg
    show _ = _ + times _ (sum _)
    rw [sum_congr fun j => (mix_alpha (l _).good hs d3 _ j).symm, ← eval_sum, ← eval_times, ← eval_add]
    congr 1; funext j k
    rw [(pool_shift l hs i (r + 1) (by omega) d2 j k).1 p, hH]; rfl
  · have := seeded_shift (l r).good (s := E.source r i) (s' := F.source r i) rfl ((l r).tape i) hs h' p
    rw [hH, ho] at this
    simp only [Me.shamirShare, Source.double, hs, ite_true]
    exact this

omit hH in
theorem additive_shift {r i t e} (h : (E.op r).draws[t]? = some e) :
    (F.me r i).additiveShare (E.op r) e.2 t = (E.me r i).additiveShare (E.op r) e.2 t + o r t i := by
  have h' : (A r).op.draws[t]? = some e := (l r).op ▸ h
  cases hs : G.seeded
  · have a := congrArg Pool.plus (pool_succ F r i)
    rw [(l r).opEq] at a
    show (F.source r i).additive ((F.source r i).receive (E.op r).batches (F.state r i).pool (F.inbox r i)).plus e.2 t =
      (E.source r i).additive ((E.source r i).receive (E.op r).batches (E.state r i).pool (E.inbox r i)).plus e.2 t + _
    rw [← a, ← pool_succ E r i]
    simp only [Source.additive, hs, Bool.false_eq_true, ite_false, Full.source, (l r).opEq]
    rw [(ho r ▸ o_mem (l r).good h' i : e.2.proj (o r t i) = o r t i).symm, ← ht hs r t e i h, ← pick_add]
    refine pick_congr _ fun b hb g hg => ?_
    obtain ⟨_, d2, d3⟩ := f.dealt hs r t e h b hb g hg
    rw [← mix_alpha (l _).good hs d3, ← eval_add]
    congr 1; funext j k
    exact (pool_shift l hs i (r + 1) (by omega) d2 j k).2
  · have := additive_seeded (l r).good (s := E.source r i) (s' := F.source r i) rfl ((l r).tape i) hs h'
    rw [ho] at this
    exact this _ _

end

theorem exists_inv {G : Committee n} {H : Members n} (L : G.scheme.LawsFor H) : ∃ inv : Nat → Table n G.ν,
    (∀ a j k, a < G.scheme.batch → H j = false → inv a j k = false) ∧
    ∀ a a' v, a < G.scheme.batch → a' < G.scheme.batch → (G.scheme.mix a').eval ((inv a).scale v) = if a' = a then v else 0 := by
  obtain ⟨inv, h⟩ := Classical.axiomOfChoice (r := fun a (b : Table n G.ν) => a < G.scheme.batch → (∀ j k, H j = false → b j k = false) ∧
      ∀ a', a' < G.scheme.batch → ∀ v, (G.scheme.mix a').eval (b.scale v) = if a' = a then v else 0) fun a => by
    by_cases lt : a < G.scheme.batch
    · obtain ⟨b, hb⟩ := L.onto a lt; exact ⟨b, fun _ => hb⟩
    · exact ⟨fun _ _ => false, fun x => absurd x lt⟩
  exact ⟨inv, fun a j k lt => (h a lt).1 j k, fun a a' v lt lt' => (h a lt).2 a' lt' v⟩

end Off
open Off Rep3
open List (range)

theorem offsetStep : OffsetStep := fun n I => by
  let H := firstHonest I.corrupt (n - I.G.scheme.d)
  have size : H.size = n - I.G.scheme.d := firstHonest_size (by have := I.laws.minority; have := I.few; omega)
  have honest : ∀ i, H i = true → I.corrupt i = false := fun i h => by
    simp only [H, firstHonest, Bool.and_eq_true, Bool.not_eq_true'] at h; exact h.1
  obtain ⟨lead, hl⟩ : ∃ i, H i = true := by
    have := I.laws.minority
    have pos : 0 < (List.finRange n).countP H := by unfold Members.size at size; omega
    obtain ⟨i, _, h⟩ := List.countP_pos_iff.1 pos
    exact ⟨i, h⟩
  obtain ⟨inv, i1, i2⟩ := exists_inv (I.laws.sets H size)
  let Hv : BitVec n := bvOfFn n fun i => if h : i < n then H ⟨i, h⟩ else false
  have hv : setOf Hv = H := by
    funext i; simp [setOf, Hv]
  let Hits (path : List (Op n)) (v : Nat → Nat → K) (x : Nat → Nat → Nat → K) : Prop :=
    ∀ r t e, (opAt path r).draws[t]? = some e → pick e.2 ((opAt path r).supply.origin t) r x = e.2.proj (v r t)
  let A (path : List (Op n)) (θ : Offsets n) (r : Nat) : Step I.G :=
    ⟨H, lead, Hv, inv, opAt path r, θ.o r, θ.z r, θ.x, fun b a i => if H i then Classical.epsilon (Hits path (θ.o · · i)) r b a else 0⟩
  let Gives (path : List (Op n)) (v : Nat → StreamId n → Nat → Nat → Nat → K) (τ : Streams n) : Prop :=
    ∀ r s F t k p, I.G.Reads (opAt path r) s F t k p → gather F ((opAt path r).supply.place s t k p) (τ s) = F.proj (v r s t k p)
  let shift (path : List (Op n)) (θ : Offsets n) : I.Ω := enc I.G.ids I.D (Classical.epsilon (Gives path fun r => (A path θ r).delta))
  refine ⟨shift, fun σ input input' sent out θ fits hx => ?_⟩
  have fit : I.G.Fits I.D (I.path out) := I.valid.fits _ (Rep3.Three.Paths.follow_branch I.C.listing out.opened)
  have gives := Classical.epsilon_spec (p := Gives (I.path out) fun r => (A (I.path out) θ r).delta) (fit.apart _)
  have hits (hs : I.G.seeded = false) (r t) (e : Item × Subfield) (j) (h : (opAt (I.path out) r).draws[t]? = some e) :
      pick e.2 ((opAt (I.path out) r).supply.origin t) r (fun s b a => (A (I.path out) θ s).target b a j) = e.2.proj (θ.o r t j) := by
    cases hj : H j
    · have : θ.o r t j = 0 := (fits.o r t j).trans (ite_eq_right fun x => Bool.false_ne_true (hj.symm.trans x))
      simp only [A, hj, Bool.false_eq_true, ite_false, this, pick_zero, Subfield.proj_zero]
    · simp only [A, hj, ite_true]
      exact Classical.epsilon_spec (p := Hits (I.path out) (θ.o · · j)) (fit.once hs _) r t e h
  have link (r) : Link (A (I.path out) θ r) I.P.inputs (I.full (σ ^^^ shift (I.path out) θ) input' sent out) (I.full σ input sent out) r := by
    have good : (A (I.path out) θ r).Good I.corrupt I.P.inputs :=
      ⟨I.laws, size, honest, hl, hv, i1, i2, fits.o r, fits.z r, fits.sum r, fits.x, fun b a i hi =>
        ite_eq_right fun x => Bool.false_ne_true (hi.symm.trans x)⟩
    have bits : ∀ bits u, opAt (I.path out) r = .input bits u → bits = inputBits I.P.inputs := fun bits u e => by
      rcases opAt_cases (I.path out) r with ⟨_, m⟩ | x
      · exact input_mem (e ▸ m)
      · rw [x] at e; cases e
    refine ⟨good, rfl, rfl, rfl, rfl, fun i id X t k p rd => ?_, bits, hx⟩
    show gather X ((opAt (I.path out) r).supply.place id t k p) (I.streams _ i id) =
      gather X ((opAt (I.path out) r).supply.place id t k p) (I.streams σ i id) + _
    by_cases z : hidden I.corrupt id = true ∧ id ∈ I.G.ids
    · rw [← delta_mem good rd, ← gives r id X t k p rd, ← gather_xor]
      refine gather_congr _ fun b hb m hm => ?_
      simp only [Inst.streams, z.1, ite_true]
      exact cut_enc _ _ _ _ _ _ z.2 (fit.inRange r id X t k p rd b hb m hm)
    · have : (A (I.path out) θ r).delta id t k p = 0 := Classical.byContradiction fun x => z (support good x)
      have e : I.streams (σ ^^^ shift (I.path out) θ) i id = I.streams σ i id := by
        funext m
        simp only [Inst.streams]
        split
        · rename_i h; exact cut_out _ _ _ _ _ _ fun x => z ⟨h, x⟩
        · rfl
      rw [this, e]; grind
  exact ⟨rfl, rfl, rfl, rfl, fun r i t e _ h p => double_shift link fit (fun _ => rfl) (fun _ => rfl) hits h p,
    fun r i t e _ h => additive_shift link fit (fun _ => rfl) hits h,
    fun r i t p _ h m => (link r).zero h m,
    fun bits u i a b _ h m p => (link 0).inputShare h m p, fun r i c key _ hc hk => (link r).dealing hc hk⟩

end Faest.Shamir
