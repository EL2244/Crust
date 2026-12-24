import OutsideTables.Proof.Honest.Ideal

/-! # The whole run on the ideal steps -/
noncomputable section
namespace OutsideTables.Honest
open Common Common.KeyOnly Finset Function Classical
open MoulinTables (Name Item Fp Split Kit Nonce committed offset)
open MoulinTables.Honest (calm)
variable {p : Profile} {H : Bytes → Out} {key : Key} {C : Finset p.Helper} {Cs : Finset p.Holder} {Q₀ : ℕ} {v : Choices p} {points : ℕ → Split p.helpers}
  {some' : ℕ → List (Vec 6 Fq)} {h : (x : Bytes ⊕ Call p) → Book p × Vault p → PMF (Two (fun _ => Out) Call.Reply x × Book p × Vault p)}
  {ΦK : ℕ → Kit p.seeds → Prop} {ΦN : ℕ → Nonce p.seeds → Prop} {ΦC : ℕ → Vec 6 Fq → Vec 5 Fq → Prop}

variable (H key C Cs Q₀ v points h ΦK ΦN ΦC) in
/-- A host with fewer answers, whose new kits, nonces and sums meet these claims. -/
structure Narrows : Prop where
  sub : ∀ x s, (h x s).support ⊆ (host H key C Cs Q₀ x s).support
  kit : ∀ n s, s.1.key = some key.pub → .kit (nameOf 0 n) ∉ s.1.made → ∀ z ∈ (h (.inr (.kit (nameOf 0 n) (v.pool n))) s).support,
    ΦK n (z.2.2.items.kits (nameOf 0 n))
  nonce : ∀ n s, s.1.key = some key.pub → .attempt (nameOf 0 n) ∉ s.1.made → ∀ z ∈ (h (.inr (.nonce (nameOf 0 n) (v.cover n))) s).support,
    ΦN n (z.2.2.items.nonces (nameOf 0 n))
  commit : ∀ n s, s.1.key = some key.pub → .attempt (nameOf 0 n) ∈ s.1.made ∧ nameOf 0 n ∉ s.1.committed ∧ s.1.tries < Q₀ ∧ (points n).Sums C (nameOf 0 n) →
    ∀ z ∈ (h (.inr (.commit (nameOf 0 n) (points n))) s).support, ΦC n (Option.getD z.1 0) (z.2.2.noise (nameOf 0 n))
theorem Narrows.all (k : Narrows H key C Cs Q₀ v points h ΦK ΦN ΦC) {α : Type} {c : Adversary p α} {s P} (a : All (host H key C Cs Q₀) c s P) : All h c s P :=
  fun r hr => a r (mem_of_sub k.sub hr)
theorem range_split {n j : ℕ} {d rest : List ℕ} (e : [] ++ List.range n = d ++ j :: rest) : d = List.range j ∧ j < n := by
  have l : d.length < n := by have := congrArg List.length e; simp at this; omega
  have a : j = d.length := by simpa [List.getElem?_range l, eq_comm] using congrArg (·[d.length]?) e
  refine ⟨?_, a ▸ l⟩
  have := congrArg (List.take d.length) e
  rw [List.take_left, List.nil_append, List.take_range, min_eq_left l.le] at this
  exact a ▸ this.symm
theorem name_ne {a b : ℕ} (e : a ≠ b) : nameOf 0 a ≠ nameOf 0 b := fun x => e (Nat.pair_eq_pair.1 x).2

variable (key Cs v) in
/-- The key is stored, the request is filed, the batch is live and no shift is drawn. -/
def Live (t : Book p × Vault p) : Prop :=
  t.1.key = some key.pub ∧ t.1.orders 0 = some v.order ∧ (t.2.shifts = fun _ => none) ∧ ∀ j ∈ v.signers \ Cs, 0 ∈ t.1.live j
theorem kits_all (k : Narrows H key C Cs Q₀ v points h ΦK ΦN ΦC) {s} (a : Live key Cs v s) (b : s.1.made = ∅ ∧ s.1.committed = ∅ ∧ s.1.tries = 0) :
    All h ((List.range (2 * v.stock)).forM fun i => do let _ ← ask (.kit (nameOf 0 i) (v.pool i))) s fun _ t => Live key Cs v t ∧ t.1.committed = ∅ ∧
      t.1.tries = 0 ∧ (∀ y, y ∈ t.1.made ↔ ∃ n ∈ List.range (2 * v.stock), y = .kit (nameOf 0 n)) ∧ ∀ n ∈ List.range (2 * v.stock), ΦK n (t.2.items.kits (nameOf 0 n)) := by
  refine All.forM (Inv := fun d t => Live key Cs v t ∧ t.1.committed = ∅ ∧ t.1.tries = 0 ∧ (∀ y, y ∈ t.1.made ↔ ∃ n ∈ d, y = .kit (nameOf 0 n)) ∧
    ∀ n ∈ d, ΦK n (t.2.items.kits (nameOf 0 n))) _ [] (fun d j rest t e ⟨lv, c, tr, m, φ⟩ => ?_) ⟨a, b.2.1, b.2.2, by simp [b.1], by simp⟩
  obtain ⟨rfl, -⟩ := range_split e
  have new : Item.kit (nameOf 0 j) ∉ t.1.made := fun x => by
    obtain ⟨n, hn, x⟩ := (m _).1 x; exact name_ne (List.mem_range.1 hn).ne' (Item.kit.inj x)
  refine All.bind (All.call fun z hz => ?_) fun _ _ x => .pure x
  have φ' := k.kit j t lv.1 new z hz
  replace hz := (mem_host lv.1).1 (k.sub _ _ hz)
  simp only [Book.act, if_neg new] at hz
  obtain ⟨y, hy, e⟩ := mem_lawWith_map.1 hz
  rw [law_vault] at hy
  obtain ⟨K, hK⟩ := kit_mem hy
  obtain ⟨⟨-, e₁⟩, e₂⟩ : (_ ∧ z.2.1 = { t.1 with made := insert (.kit (nameOf 0 j)) t.1.made }) ∧ z.2.2 = y.2 := by simpa only [Prod.mk.injEq] using e.symm
  refine ⟨by simpa only [Live, e₁, e₂, hK] using lv, by rw [e₁]; exact c, by rw [e₁]; exact tr, fun y => by simp [e₁, m, or_and_right, exists_or, or_comm], fun n hn => ?_⟩
  rcases List.mem_append.1 hn with hn | hn
  · simpa only [e₂, hK, update_of_ne (name_ne (List.mem_range.1 hn).ne)] using φ n hn
  · rwa [List.mem_singleton.1 hn]
theorem nonces_all (k : Narrows H key C Cs Q₀ v points h ΦK ΦN ΦC) (q : v.stock ≤ Q₀) (sums : ∀ i, (points i).Sums C (nameOf 0 i)) {s} (a : Live key Cs v s)
    (b : s.1.committed = ∅ ∧ s.1.tries = 0 ∧ ∀ n, .attempt n ∉ s.1.made) :
    All h ((List.range v.stock).mapM fun i => do let _ ← ask (.nonce (nameOf 0 i) (v.cover i)); (·.getD 0) <$> ask (.commit (nameOf 0 i) (points i))) s
      fun o t => Live key Cs v t ∧ s.1.made ⊆ t.1.made ∧ t.2.items.kits = s.2.items.kits ∧ ∀ n < v.stock, nameOf 0 n ∈ t.1.committed ∧
        ΦN n (t.2.items.nonces (nameOf 0 n)) ∧ ΦC n (o.getD n 0) (t.2.noise (nameOf 0 n)) := by
  refine (All.mapM (Inv := fun d (o : List (Vec 6 Fq)) t => Live key Cs v t ∧ s.1.made ⊆ t.1.made ∧ t.2.items.kits = s.2.items.kits ∧ t.1.tries = d.length ∧
    o.length = d.length ∧ (∀ a, .attempt a ∈ t.1.made ∨ a ∈ t.1.committed → ∃ n ∈ d, a = nameOf 0 n) ∧ ∀ n ∈ d, nameOf 0 n ∈ t.1.committed ∧
      ΦN n (t.2.items.nonces (nameOf 0 n)) ∧ ΦC n (o.getD n 0) (t.2.noise (nameOf 0 n))) _ [] [] (fun d j rest o t e ⟨lv, m, ki, tr, len, old, φ⟩ => ?_)
    ⟨a, subset_rfl, rfl, b.2.1, rfl, by simp [b.1, b.2.2], by simp⟩).mono fun o t x => ⟨x.1, x.2.1, x.2.2.1, fun n hn => by
      simpa using x.2.2.2.2.2.2 n (by simpa using hn)⟩
  obtain ⟨rfl, lt⟩ := range_split e
  rw [List.length_range] at tr len
  have new : ¬ (Item.attempt (nameOf 0 j) ∈ t.1.made ∨ nameOf 0 j ∈ t.1.committed) := fun x => by
    obtain ⟨n, hn, x⟩ := old _ x; exact name_ne (List.mem_range.1 hn).ne' x
  refine All.bind (M := fun _ u => u.1 = { t.1 with made := insert (.attempt (nameOf 0 j)) t.1.made } ∧ ∃ N, ΦN j N ∧
    u.2 = { t.2 with items := { t.2.items with nonces := update t.2.items.nonces (nameOf 0 j) N } }) (All.call fun z hz => ?_) fun _ u ⟨e₁, N, hN, e₂⟩ => ?_
  · have φ' := k.nonce j t lv.1 (not_or.1 new).1 z hz
    replace hz := (mem_host lv.1).1 (k.sub _ _ hz)
    simp only [Book.act, if_neg (not_or.1 new).1] at hz
    obtain ⟨y, hy, e⟩ := mem_lawWith_map.1 hz
    rw [law_vault] at hy
    obtain ⟨N, hN⟩ := nonce_mem hy
    obtain ⟨⟨-, e₁⟩, e₂⟩ : (_ ∧ z.2.1 = { t.1 with made := insert (.attempt (nameOf 0 j)) t.1.made }) ∧ z.2.2 = y.2 := by simpa only [Prod.mk.injEq] using e.symm
    exact ⟨e₁, N, by simpa only [e₂, hN, update_self] using φ', e₂.trans hN⟩
  have key' : u.1.key = some key.pub := by rw [e₁]; exact lv.1
  have go : Item.attempt (nameOf 0 j) ∈ u.1.made ∧ nameOf 0 j ∉ u.1.committed ∧ u.1.tries < Q₀ ∧ (points j).Sums C (nameOf 0 j) := by
    rw [e₁]; exact ⟨Set.mem_insert .., (not_or.1 new).2, tr.trans_lt (lt.trans_le q), sums j⟩
  refine All.map (All.call fun z hz => ?_)
  have φ' := k.commit j u key' go z hz
  replace hz := (mem_host key').1 (k.sub _ _ hz)
  simp only [Book.act, if_pos go] at hz
  obtain ⟨y, hy, e⟩ := mem_lawWith_map.1 hz
  rw [law_vault] at hy
  obtain ⟨w, -, hw⟩ := (PMF.mem_support_bind_iff _ _ _).1 hy
  have e₃ : z.2.2 = { u.2 with noise := update u.2.noise (nameOf 0 j) (modq (∑ a, w a).1) } :=
    (congrArg Prod.snd e.symm).trans (congrArg Prod.snd ((PMF.mem_support_pure_iff _ _).1 hw))
  have e₄ : z.2.1 = { u.1 with committed := insert (nameOf 0 j) u.1.committed, tries := u.1.tries + 1 } := congrArg (·.1.2) e.symm
  refine ⟨by simpa only [Live, e₁, e₂, e₃, e₄] using lv, by rw [e₄, e₁]; exact m.trans (Set.subset_insert ..), by rw [e₃, e₂]; exact ki, by simp [e₄, e₁, tr],
    by simp [len], fun a ha => ?_, fun n hn => ?_⟩
  · by_cases x : a = nameOf 0 j
    · exact ⟨j, by simp, x⟩
    · obtain ⟨n, hn, x⟩ := old a (by simpa [e₄, e₁, x] using ha)
      exact ⟨n, by simp [List.mem_range.1 hn], x⟩
  · rcases List.mem_append.1 hn with hn | hn
    · have lt := List.mem_range.1 hn
      have := φ n hn
      rw [List.getD_append _ _ _ _ (len ▸ lt)]
      simpa only [e₄, e₃, e₂, e₁, update_of_ne (name_ne lt.ne), Set.mem_insert_iff, name_ne lt.ne, false_or] using this
    · obtain rfl := List.mem_singleton.1 hn
      refine ⟨by simp [e₄], by simpa only [e₃, e₂, update_self] using hN, ?_⟩
      rwa [List.getD_append_right _ _ _ _ len.le, len, Nat.sub_self]

/-- Each end of the run beside such a host. -/
theorem run_all (k : Narrows H key C Cs Q₀ v points h ΦK ΦN ΦC) (run : Stands C Cs Q₀ v key) (ch : ∀ i, (points i).Sums C (nameOf 0 i) ∧ (some' i).length + 1 = p.T₂)
    (msg msg' : Bytes) : All h (coordinate C Cs v points some' msg msg') ({}, {}) fun o t =>
      (∀ n < 2 * v.stock, ΦK n (t.2.items.kits (nameOf 0 n))) ∧ (∀ n < v.stock, ΦN n (t.2.items.nonces (nameOf 0 n)) ∧ ∃ Ω, ΦC n Ω (t.2.noise (nameOf 0 n)) ∧
        (o.terms n).sum = Ω + Common.image key.1.2 (v.helped C (nameOf 0 n))) ∧ BothServed H key t.2 (idealNoise C v key t.2 o) t.1 v msg msg' o ∧
      ∀ i, Tame v H key msg msg' → i + 1 < v.stock → Quiet H key v msg msg' i t.2 (idealNoise C v key t.2 o) → BothMet H key t.2 (idealNoise C v key t.2 o) v i o := by
  rw [coordinate]
  refine All.bind (M := fun r s => r = some key.pub ∧ s = ({ key := some key.pub, keyed := True }, {})) (k.all (All.call fun r hr => ?_)) ?_
  · obtain ⟨z, hz, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
    simp only [parties, Book.step, if_false] at hz
    obtain ⟨y, hy, rfl⟩ := mem_lawWith_map.1 hz
    rw [law_vault] at hy
    simp only [beside, Vault.answer, if_pos run.2.2.2.2.2.2.2] at hy
    rw [(PMF.mem_support_pure_iff _ _).1 hy]; exact ⟨rfl, rfl⟩
  rintro _ _ ⟨rfl, rfl⟩
  refine All.bind (M := fun _ s => s = ({ key := some key.pub, keyed := True, orders := update (fun _ => none) 0 (some v.order) }, {}))
    (k.all (All.act rfl (by simp only [Book.act, if_true]; rfl) rfl)) ?_
  rintro _ _ rfl
  let G (t : Book p × Vault p) := (t.1.key = some key.pub ∧ t.1.orders 0 = some v.order ∧ t.2.shifts = fun _ => none) ∧ t.1.made = ∅ ∧ t.1.committed = ∅ ∧ t.1.tries = 0
  refine (k.all (round_join (book := Prod.fst) (G := fun _ _ t => G t) (fun d j rest out t sp g z => ?_) ⟨⟨rfl, by simp, rfl⟩, rfl, rfl, rfl⟩
    fun _ _ => rfl)).bind fun _ s ⟨g, lv⟩ => ?_
  · have hj := mem_sdiff.1 (split_list sp).1
    refine All.bind (M := fun _ u => u = ({ t.1 with salts := update t.1.salts j 1, newest := update t.1.newest j (some 1) }, t.2))
      (All.act g.1.1 (act_draw hj.2 z) rfl) ?_
    rintro _ _ rfl
    exact All.act g.1.1 (act_join (x := v.order) g.1.2.1 run.2.2.2.1 hj.1 (update_self ..)) ⟨g, rfl⟩
  refine (kits_all k ⟨g.1.1, g.1.2.1, g.1.2.2, lv⟩ g.2).bind fun _ s ⟨lv, c, tr, m, φ⟩ => ?_
  refine (nonces_all k run.2.2.2.2.2.2.1 (fun i => (ch i).1) lv ⟨c, tr, fun n x => by simpa using (m _).1 x⟩).bind fun Ω t ⟨lv, m', ki, ψ⟩ => ?_
  refine (k.all (round_take (book := Prod.fst) (s₀ := 0) (c := fun i => committed v.digits key.pub.1.2 0
      (some' i ++ [Ω.getD i 0 + Common.image key.pub.1.2 (v.helped C (nameOf 0 i)) - (some' i).sum])) (G := fun _ _ u => u.2 = t.2 ∧ u.1.made = t.1.made ∧ u.1.committed = t.1.committed ∧ u.1.orders = t.1.orders)
    (fun d j rest out u sp g ky li => ?_) ⟨rfl, rfl, rfl, rfl⟩ lv.1 lv.2.1 lv.2.2.2)).bind fun _ u ⟨g, st⟩ => ?_
  · refine All.act ky (act_take li fun x hx => ?_) ⟨g, rfl⟩
    obtain rfl : v.order = x := Option.some.inj (lv.2.1.symm.trans (g.2.2.2 ▸ hx))
    have nm {a : ℕ} (e : a.unpair.1 = 0) : a = nameOf 0 a.unpair.2 := by rw [nameOf, ← e, Nat.pair_unpair]
    exact ⟨fun a ha => g.2.2.1 ▸ nm (a := a) ha.1 ▸ (ψ a.unpair.2 ha.2).1, fun κ hκ => g.2.1 ▸ m' ((m _).2 ⟨_, List.mem_range.2 hκ.2, congrArg _ (nm hκ.1)⟩)⟩
  generalize ht : (fun i => some' i ++ [Ω.getD i 0 + Common.image key.pub.1.2 (v.helped C (nameOf 0 i)) - (some' i).sum]) = terms at st ⊢
  have sum (i) : (terms i).length = p.T₂ ∧ (terms i).sum = Ω.getD i 0 + Common.image key.1.2 (v.helped C (nameOf 0 i)) := by
    rw [← ht]; exact ⟨by simpa using (ch i).2, by simp [Key.pub]⟩
  refine (k.all (listsRun p _ _ _ _ (world H key C Cs Q₀ t.2.items t.2.noise) _ H key _ _ C Cs Q₀ v 0 terms (idealNoise C v key t.2 { terms }) msg msg' u
    (meets v 0) run (fun i _ => ⟨(sum i).1, by simp [idealNoise], rfl⟩) ⟨by rw [g.1], by rw [g.1]⟩ (by rw [world]; dsimp only; rw [g.1]; exact lv.2.2.1)
    (by rw [← ht]; exact st))).mono fun o w ⟨inv, tm, x⟩ => ?_
  have e : idealNoise C v key w.2 o = idealNoise C v key t.2 { terms } := funext fun n => by simp only [idealNoise, show w.2.noise = _ from inv.2, tm]
  rw [e, show w.2.noise = _ from inv.2, tm]
  refine ⟨fun n hn => ?_, fun n hn => ⟨?_, _, (ψ n hn).2.2, (sum n).2⟩, x w.2 inv.1 rfl⟩ <;> rw [show w.2.items = _ from inv.1]
  exacts [ki ▸ φ n (List.mem_range.2 hn), (ψ n hn).2.1]

/-! ## The point -/
theorem answer_shifts {x : Ask p} {V : Vault p} (hx : ∀ e l i, x ≠ .plus e l i) {z} (hz : z ∈ (Vault.answer key x V).support) : z.2.shifts = V.shifts := by
  cases x
  case plus => exact absurd rfl (hx _ _ _)
  case nonce => obtain ⟨_, e⟩ := nonce_mem hz; rw [e]
  case kit => obtain ⟨_, e⟩ := kit_mem hz; rw [e]
  case commit => obtain ⟨_, -, e⟩ := (PMF.mem_support_bind_iff _ _ _).1 hz; rw [(PMF.mem_support_pure_iff _ _).1 e]
  case complete => obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hz; rfl
  all_goals rw [(PMF.mem_support_pure_iff _ _).1 hz]
theorem exists_still {α : Type} (c : Code p α) {V : Vault p} (s : Still V) : ∃ r ∈ (lawWith (beside H key) c V).support, Still r.2 := by
  induction c generalizing V with
  | ret a => exact ⟨(a, V), (PMF.mem_support_pure_iff _ _).2 rfl, s⟩
  | draw l k ih =>
    obtain ⟨b, hb⟩ := l.support_nonempty; obtain ⟨r, hr, x⟩ := ih b s
    exact ⟨r, (PMF.mem_support_bind_iff _ _ _).2 ⟨b, hb, hr⟩, x⟩
  | ask x k ih =>
    obtain ⟨z, hz, a⟩ : ∃ z ∈ (beside H key x V).support, Still z.2 := by
      rcases x with x | x
      · exact ⟨(H x, V), (PMF.mem_support_pure_iff _ _).2 rfl, s⟩
      · by_cases c : ∃ e l i, x = .plus e l i
        · obtain ⟨e, l, i, rfl⟩ := c; exact plus_still (key := key) s e l i
        · obtain ⟨z, hz⟩ := (Vault.answer key x V).support_nonempty
          exact ⟨z, hz, by simpa only [Still, answer_shifts (fun e l i x => c ⟨e, l, i, x⟩) hz] using s⟩
    obtain ⟨r, hr, x⟩ := ih z.1 a
    exact ⟨r, (PMF.mem_support_bind_iff _ _ _).2 ⟨z, hz, hr⟩, x⟩
theorem host_still (x) {s : Book p × Vault p} (a : Still s.2) : ∃ z ∈ (host H key C Cs Q₀ x s).support, Still z.2.2 :=
  let ⟨r, hr, b⟩ := exists_still (H := H) (key := key) (parties C Cs Q₀ x s.1) a; ⟨_, (PMF.mem_support_map_iff _ _ _).2 ⟨r, hr, rfl⟩, b⟩
/-- A call that draws an item or a noise keeps the shifts. -/
theorem draw_shifts {x : Call p} (hx : (∃ a b, x = .kit a b) ∨ (∃ a b, x = .nonce a b) ∨ ∃ a b, x = .commit a b) {s : Book p × Vault p} {z}
    (hz : z ∈ (host H key C Cs Q₀ (.inr x) s).support) : z.2.2.shifts = s.2.shifts := by
  obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hz
  cases k : s.1.key <;> rcases hx with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> simp only [parties, Book.step, k, Book.act] at hy <;> (try split_ifs at hy) <;> first
    | rw [mem_lawWith_pure.1 hy]
    | (obtain ⟨u, hu, rfl⟩ := mem_lawWith_map.1 hy; rw [law_vault] at hu; exact answer_shifts (fun _ _ _ x => by cases x) hu)
variable (H key C v) in
/-- The answers of the point. -/
def want (i : ℕ) (msg msg' : Bytes) : (x : Bytes ⊕ Call p) → Book p × Vault p → Two (fun _ => Out) Call.Reply x × Book p × Vault p → Prop
  | .inr (.kit κ _), _, z => Wanted H key i v msg msg' κ.unpair.2 (z.2.2.items.kits κ)
  | .inr (.nonce a known), _, z => z.2.2.items.nonces a = calm (p := p.helpers) key known
  | .inr (.commit a _), _, z => Option.getD z.1 0 = Common.image key.1.2 (target C v a) ∧ z.2.2.noise a = modq (target C v a).1
  | _, _, z => Still z.2.2
theorem narrows {i msg msg'} (run : Stands C Cs Q₀ v key) (tame : Tame v H key msg msg') :
    Narrows H key C Cs Q₀ v points (prefer (host H key C Cs Q₀) (want H key C v i msg msg')) (Wanted H key i v msg msg')
      (fun n N => N = calm (p := p.helpers) key (v.cover n))
      fun n Ω y => Ω = Common.image key.1.2 (target C v (nameOf 0 n)) ∧ y = modq (target C v (nameOf 0 n)).1 where
  sub _ _ _ hr := (mem_prefer hr).1
  kit n s k new z hz := by
    obtain ⟨y, hy, a⟩ := kit_wanted (V := s.2) run tame i n (nameOf 0 n) (v.pool n)
    simpa [want] using (mem_prefer hz).2 ⟨(some y.1, { s.1 with made := insert (.kit (nameOf 0 n)) s.1.made }, y.2), (mem_host k).2 (by
      simp only [Book.act, if_neg new]; exact mem_lawWith_map.2 ⟨y, by rwa [law_vault], rfl⟩), by simpa [want] using a⟩
  nonce n s k new z hz := by
    obtain ⟨y, hy, a⟩ := nonce_calm (key := key) (V := s.2) (nameOf 0 n) (v.cover n)
    exact (mem_prefer hz).2 ⟨(some y.1, { s.1 with made := insert (.attempt (nameOf 0 n)) s.1.made }, y.2), (mem_host k).2 (by
      simp only [Book.act, if_neg new]; exact mem_lawWith_map.2 ⟨y, by rwa [law_vault], rfl⟩), a⟩
  commit n s k go z hz := (mem_prefer hz).2 ⟨(some _, { s.1 with committed := insert (nameOf 0 n) s.1.committed, tries := s.1.tries + 1 }, _), (mem_host k).2 (by
      simp only [Book.act, if_pos go]
      exact mem_lawWith_map.2 ⟨_, by rw [law_vault]; exact commit_reaches run.1 run.2.1 _ _ (target C v (nameOf 0 n)), rfl⟩), rfl, update_self ..⟩
theorem still_all {i msg msg'} {α : Type} (c : Adversary p α) :
    All (prefer (host H key C Cs Q₀) (want H key C v i msg msg')) c ({}, {}) fun _ t => Still t.2 :=
  All.inv (Inv := fun t : Book p × Vault p => Still t.2) (fun x s a r hr => by
    obtain ⟨m, w⟩ := mem_prefer hr
    rcases x with x | x
    · exact w (host_still _ a)
    · cases x <;> first | exact w (host_still _ a) | simpa only [Still, draw_shifts (by simp) m] using a) c fun _ _ e => by simp at e

end Honest
open Honest Common Common.KeyOnly Function Classical
open MoulinTables.Honest (calm)
theorem signsWhen : SignsWhen := fun _ C Cs Q v points _ H key msg msg' run ch r hr =>
  (run_all (ΦK := fun _ _ => True) (ΦN := fun _ _ => True) (ΦC := fun _ _ _ => True) (h := host H key C Cs Q) (v := v) (points := points)
    ⟨fun _ _ => subset_rfl, fun _ _ _ _ _ _ => trivial, fun _ _ _ _ _ _ => trivial, fun _ _ _ _ _ _ => trivial⟩ run ch msg msg' _ (mem_run.1 hr)).2.2.1
theorem maySign : MaySign := fun p C Cs Q v points some' H key msg msg' i run ch tame hi => by
  obtain ⟨⟨o, B, V⟩, hr⟩ := (lawWith (prefer (host H key C Cs Q) (want H key C v i msg msg')) (coordinate C Cs v points some' msg msg') ({}, {})).support_nonempty
  obtain ⟨a, b, -, c⟩ := run_all (narrows run tame) run ch msg msg' _ hr
  refine ⟨((o, B), V), mem_run.2 (mem_of_sub (narrows (points := points) run tame).sub hr), c i tame hi
    (quiet_of hi (still_all _ _ hr) (fun n hn => ?_) (fun n hn => (b n hn).1) a)⟩
  obtain ⟨-, _, ⟨rfl, y⟩, s⟩ := b n hn
  dsimp only at y s
  obtain ⟨t₁, t₂⟩ := target_add (C := C) (v := v) (nameOf 0 n)
  rw [Prod.fst_add, modq_add] at t₁; rw [Prod.snd_add, modq_add] at t₂
  simp only [idealNoise, Nat.unpair_pair, s, y, t₁, Prod.mk.injEq, true_and, Common.image]
  rw [← t₁, app_add, ← t₂]; abel

end OutsideTables
