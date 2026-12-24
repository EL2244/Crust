import OutsideTables.Proof.Honest.Wire.Hand
import OutsideTables.Proof.Honest.Wire.Hands
import OutsideTables.Proof.Honest.Lists

/-! # The whole run on messages -/
noncomputable section
namespace OutsideTables.Wire.Calm
open Common Common.KeyOnly Finset Function Classical
open Common.LowBits (fixed_bind fixed_pure fixed_sample fixed_map fixed_each)
open MoulinTables (Name Item Fp committed)
open MoulinTables.Honest (calm)
open OutsideTables.Honest
variable {p : Profile} {R : Rings p} (H : Bytes → Out) (g : Tables R) (C C' : Finset p.Helper) (Cs : Finset p.Holder) (cap : ℕ) (key : Key)
  (v : Choices p) (named : p.Helper → KeyPart R) (ν : Named R) (msg msg' : Bytes) (i₀ : ℕ)

/-- A host with fewer answers. If `pt` holds, it takes the draws of the point at which all tests pass, with the noises `Z`. -/
structure Guide (h : (x : Bytes ⊕ Move R) → State R → PMF (Two (fun _ => Out) Move.Reply x × State R)) (pt : Prop) (Z : ℕ → p.Helper → Pair) : Prop where
  sub : ∀ x s, (h x s).support ⊆ (host H g C C' Cs cap key x s).support
  kit : pt → ∀ n, ∀ s : State R, s.book.key = some key.pub → .kit (nameOf 0 n) ∉ s.book.made →
    All h (play (.call (.kit (nameOf 0 n) (v.pool n)))) s fun _ t => Wanted H key i₀ v msg msg' n (t.1.2.items.kits (nameOf 0 n))
  nonce : pt → ∀ n, ∀ s : State R, s.book.key = some key.pub → .attempt (nameOf 0 n) ∉ s.book.made →
    All h (play (.call (.nonce (nameOf 0 n) (v.cover n)))) s fun _ t => t.1.2.items.nonces (nameOf 0 n) = calm (p := p.helpers) key (v.cover n)
  hand : pt → ∀ a ∉ C, ∀ s, Before C key v named ν a s → All h (play (.hand a 0 ν)) s fun _ t => ∀ n < v.stock, t.2 (nameOf 0 n) = s.2 (nameOf 0 n) + Z n a
  plus : pt → ∀ e l i, ∀ s : State R, s.book.key = some key.pub → Still s.1.2 → All h (play (.call (.plus e l i))) s fun _ t => Still t.1.2
/-- The state before the first hand-off. -/
structure Early (s : State R) : Prop where
  (key : s.book.key = some key.pub) (order : s.book.orders 0 = some v.order) (points : s.1.1.key = named) (handed : s.1.1.handed = ∅)
  (named : s.1.1.named 0 = none) (tries : s.book.tries = 0) (note : s.2 = 0) (shifts : s.1.2.shifts = fun _ => none)

variable {H g C C' Cs cap key v named ν msg msg' i₀} {ε ε' : ℝ} {h : (x : Bytes ⊕ Move R) → State R → PMF (Two (fun _ => Out) Move.Reply x × State R)}
  {pt : Prop} {Z : ℕ → p.Helper → Pair} (G : Guide H g C C' Cs cap key v named ν msg msg' i₀ h pt Z) {s : State R}
theorem all_when {Q σ α : Type} {A : Q → Type} {h : (x : Q) → σ → PMF (A x × σ)} {c : Prog Q A α} {s : σ} {P : α → σ → Prop} (a : pt → All h c s P) :
    All h c s fun x t => pt → P x t := fun r hr x => a x r hr
theorem split_range {n j : ℕ} {d rest : List ℕ} (e : [] ++ List.range n = d ++ j :: rest) : j ∉ d ∧ j < n :=
  ⟨fun x => (List.nodup_append.1 (e ▸ List.nodup_range : (d ++ j :: rest).Nodup)).2.2 j x j (by simp) rfl, List.mem_range.1 (by rw [← List.nil_append (List.range n), e]; simp)⟩
include G
theorem Guide.all {α : Type} {c : Player R α} {P : α → State R → Prop} (a : All (host H g C C' Cs cap key) c s P) : All h c s P :=
  fun r hr => a r (mem_of_sub G.sub hr)
theorem Guide.meets {I T y₀ Y} (m : Meets (world H g C C' Cs cap key I v T y₀) (T.hands C Cs v) H key I Y Cs v T.sealed) :
    Meets { world H g C C' Cs cap key I v T y₀ with host := h, Inv s := (world H g C C' Cs cap key I v T y₀).Inv s ∧ (pt → Still s.1.2) }
      (T.hands C Cs v) H key I Y Cs v T.sealed :=
  have still {s t : State R} (e : t.1.2.shifts = s.1.2.shifts) (a : pt → Still s.1.2) : pt → Still t.1.2 := fun x z y hy => a x z y (e ▸ hy)
  { hash := fun x s => G.all (m.hash x s)
    plus := fun e l i s iv hk => ((G.all (m.plus e l i s iv.1 hk)).and (all_when fun x => (G.plus x e l i s hk (iv.2 x)).map)).mono fun _ _ k =>
      ⟨⟨k.1.1, k.2⟩, k.1.2⟩
    list := fun l s a iv b => (G.all (m.list l s a iv.1 b)).mono fun _ _ k => ⟨⟨k.1, still k.2.1 iv.2⟩, k.2⟩
    ahead := fun l e held i B₀ s y π a iv b c d e' f g' k => (G.all (m.ahead l e held i B₀ s y π a iv.1 b c d e' f g' k)).mono fun _ _ k =>
      ⟨⟨k.1, still k.2.1 iv.2⟩, k.2⟩
    test := fun l e held i B₀ s π x a iv b c d e' f => (G.all (m.test l e held i B₀ s π x a iv.1 b c d e' f)).mono fun _ _ k =>
      ⟨⟨k.1, still k.2.1 iv.2⟩, k.2⟩ }
theorem Guide.kits (e : Early key v named s) (m : s.book.made = ∅) :
    All h ((List.range (2 * v.stock)).forM fun i => do let _ ← play (R := R) (.call (.kit (nameOf 0 i) (v.pool i)))) s fun _ t =>
      Early key v named t ∧ t.book.live = s.book.live ∧ (∀ n, .attempt n ∉ t.book.made) ∧
      ∀ n < 2 * v.stock, .kit (nameOf 0 n) ∈ t.book.made ∧ (pt → Wanted H key i₀ v msg msg' n (t.1.2.items.kits (nameOf 0 n))) := by
  refine (All.forM (Inv := fun d t => Early key v named t ∧ t.book.live = s.book.live ∧ (∀ y ∈ t.book.made, ∃ n ∈ d, y = .kit (nameOf 0 n)) ∧
    ∀ n ∈ d, .kit (nameOf 0 n) ∈ t.book.made ∧ (pt → Wanted H key i₀ v msg msg' n (t.1.2.items.kits (nameOf 0 n)))) _ []
    (fun d j rest t sp ⟨a, b, c, k⟩ => ?_) ⟨e, rfl, by simp [m], by simp⟩).mono fun _ t k => ⟨k.1, k.2.1, fun n hn => by simpa using k.2.2.1 _ hn, by simpa using k.2.2.2⟩
  have new : .kit (nameOf 0 j) ∉ t.book.made := fun x => by
    obtain ⟨n, hn, x⟩ := c _ x
    exact (split_range sp).1 ((Nat.pair_eq_pair.1 (Item.kit.inj x)).2 ▸ hn)
  refine ((G.all (all_call (P := fun _ w => ∃ κ, w = t.put { t.book with made := insert (.kit (nameOf 0 j)) t.book.made }
    { t.1.2 with items := { t.1.2.items with kits := update t.1.2.items.kits (nameOf 0 j) κ } }) a.key (by trivial) fun z hz => ?_)).and
      (all_when fun x => G.kit x j t a.key new)).bind fun _ w ⟨⟨κ, x⟩, y⟩ => .pure ?_
  · rw [Book.act, if_neg new] at hz
    obtain ⟨y, hy, rfl⟩ := mem_lawWith_map.1 hz
    rw [law_vault] at hy
    obtain ⟨κ, x⟩ := kit_mem hy
    exact ⟨κ, by rw [x]⟩
  subst x
  refine ⟨⟨a.key, a.order, a.points, a.handed, a.named, a.tries, a.note, a.shifts⟩, b, fun z hz => ?_, fun n hn => ?_⟩
  · exact hz.elim (fun x => ⟨j, by simp, x⟩) fun x => (c z x).imp fun _ y => ⟨by simp [y.1], y.2⟩
  · by_cases x : n = j
    · subst x; exact ⟨.inl rfl, y⟩
    · have := k n (by simpa [x] using hn)
      exact ⟨.inr this.1, fun q => by simpa [State.put, x] using this.2 q⟩
theorem Guide.nonces (e : Early key v named s) (m : ∀ n, .attempt n ∉ s.book.made) :
    All h ((List.range v.stock).forM fun i => do let _ ← play (R := R) (.call (.nonce (nameOf 0 i) (v.cover i)))) s fun _ t =>
      Early key v named t ∧ t.book.live = s.book.live ∧ s.book.made ⊆ t.book.made ∧ t.1.2.items.kits = s.1.2.items.kits ∧
      ∀ n < v.stock, .attempt (nameOf 0 n) ∈ t.book.made ∧ (pt → t.1.2.items.nonces (nameOf 0 n) = calm (p := p.helpers) key (v.cover n)) := by
  refine (All.forM (Inv := fun d t => Early key v named t ∧ t.book.live = s.book.live ∧ s.book.made ⊆ t.book.made ∧ t.1.2.items.kits = s.1.2.items.kits ∧
    (∀ y, .attempt y ∈ t.book.made → ∃ n ∈ d, y = nameOf 0 n) ∧
    ∀ n ∈ d, .attempt (nameOf 0 n) ∈ t.book.made ∧ (pt → t.1.2.items.nonces (nameOf 0 n) = calm (p := p.helpers) key (v.cover n))) _ []
    (fun d j rest t sp ⟨a, b, b', b'', c, k⟩ => ?_) ⟨e, rfl, subset_rfl, rfl, fun y x => absurd x (m y), by simp⟩).mono fun _ t k =>
      ⟨k.1, k.2.1, k.2.2.1, k.2.2.2.1, by simpa using k.2.2.2.2.2⟩
  have new : .attempt (nameOf 0 j) ∉ t.book.made := fun x => by
    obtain ⟨n, hn, x⟩ := c _ x
    exact (split_range sp).1 ((Nat.pair_eq_pair.1 x).2 ▸ hn)
  refine ((G.all (all_call (P := fun _ w => ∃ κ, w = t.put { t.book with made := insert (.attempt (nameOf 0 j)) t.book.made }
    { t.1.2 with items := { t.1.2.items with nonces := update t.1.2.items.nonces (nameOf 0 j) κ } }) a.key (by trivial) fun z hz => ?_)).and
      (all_when fun x => G.nonce x j t a.key new)).bind fun _ w ⟨⟨κ, x⟩, y⟩ => .pure ?_
  · rw [Book.act, if_neg new] at hz
    obtain ⟨y, hy, rfl⟩ := mem_lawWith_map.1 hz
    rw [law_vault] at hy
    obtain ⟨κ, x⟩ := nonce_mem hy
    exact ⟨κ, by rw [x]⟩
  subst x
  refine ⟨⟨a.key, a.order, a.points, a.handed, a.named, a.tries, a.note, a.shifts⟩, b, fun z hz => .inr (b' hz), b'', fun z hz => ?_, fun n hn => ?_⟩
  · exact hz.elim (fun x => ⟨j, by simp, Item.attempt.inj x⟩) fun x => (c z x).imp fun _ y => ⟨by simp [y.1], y.2⟩
  · by_cases x : n = j
    · subst x; exact ⟨.inl rfl, y⟩
    · have := k n (by simpa [x] using hn)
      exact ⟨.inr this.1, fun q => by simpa [State.put, x] using this.2 q⟩
theorem Guide.hands (f : Fine C C' Cs R ε ε') (fit : v.order.Fits) (hc : v.stock ≤ cap) (b : Before C key v named ν 0 s) :
    All h (each p.M fun a => (·.getD ⟨0, 0, 0, 0⟩) <$> play (.hand a 0 ν)) s fun o t => ∃ u : p.Helper → Fin p.most → Pair,
      (∀ a, (a ∉ C → o a = handAt g C Cs (pointsOf g C' key named ν s.1.2.items a) (namedOf named ν) key.1.2 a (u a) 0 v.order) ∧
        (∀ i, Within C (nameOf 0 i) a (beyond (u a) i)) ∧ (pt → a ∉ C → ∀ n < v.stock, beyond (u a) n = Z n a)) ∧
      (Before C key v named ν p.M t ∧ t.1.2 = s.1.2 ∧ t.book.live = s.book.live) ∧ ∀ n, t.2 (nameOf 0 n) = s.2 (nameOf 0 n) + ∑ a, beyond (u a) n := by
  refine (all_each_sum (μ := fun t : State R => fun n => t.2 (nameOf 0 n)) (φ := fun u : Fin p.most → Pair => beyond u) 0
    (out := fun a (x : Handed R) u => (a ∉ C → x = handAt g C Cs (pointsOf g C' key named ν s.1.2.items a) (namedOf named ν) key.1.2 a u 0 v.order) ∧
      (∀ i, Within C (nameOf 0 i) a (beyond u i)) ∧ (pt → a ∉ C → ∀ n < v.stock, beyond u n = Z n a))
    (Inv := fun k t => Before C key v named ν k t ∧ t.1.2 = s.1.2 ∧ t.book.live = s.book.live) (fun a t k => ?_) ⟨b, rfl, rfl⟩).mono
    fun o t ⟨u, a, b, c⟩ => ⟨u, a, by rwa [Nat.zero_add] at b, fun n => by simpa using congrFun c n⟩
  rw [Nat.zero_add] at k ⊢
  have zero (i) : beyond (0 : Fin p.most → Pair) i = 0 := by unfold beyond; split_ifs <;> rfl
  by_cases ha : a ∈ C
  · refine ((G.all (hand_refused ha)).mono fun _ w e => ?_).map
    subst e
    exact ⟨0, ⟨fun c => absurd ha c, fun i => by rw [zero]; exact ⟨fun _ => rfl, fun _ => rfl⟩, fun _ c => absurd ha c⟩, ⟨k.1.skip ha, k.2⟩,
      funext fun n => by simp [zero]⟩
  refine (((G.all (all_play (P := fun r w => ∃ u, (∀ i, Within C (nameOf 0 i) a (beyond u i)) ∧ r = some (handAt g C Cs (pointsOf g C' key named ν t.1.2.items a)
    (namedOf named ν) key.1.2 a u 0 v.order) ∧ w = t.handed cap v named ν a u) fun r hr => ?_)).and (all_when fun x => G.hand x a ha t k.1)).mono
      fun r w ⟨⟨u, wi, e₁, e₂⟩, y⟩ => ?_).map
  · rw [hand_law f fit hc ha k.1, PMF.mem_support_map_iff] at hr
    obtain ⟨u, hu, rfl⟩ := hr
    refine ⟨u, fun i => ?_, rfl, rfl⟩
    unfold beyond
    split_ifs with lt
    · have := LowBits.mem_support_each.1 hu ⟨i, lt⟩
      split_ifs at this
      · exact noise_within ha this
      · rw [(PMF.mem_support_pure_iff _ _).1 this]; exact ⟨fun _ => rfl, fun _ => rfl⟩
    · exact ⟨fun _ => rfl, fun _ => rfl⟩
  subst e₁ e₂
  obtain ⟨c, t', x⟩ := counted_eq (cap := cap) (List.range v.stock) t.book
  have add (n) : (t.handed cap v named ν a u).2 (nameOf 0 n) = t.2 (nameOf 0 n) + beyond u n := by simp [State.handed]
  exact ⟨u, ⟨fun _ => by rw [← k.2.1]; rfl, wi, fun q _ n hn => add_left_cancel ((add n).symm.trans (y q n hn))⟩,
    ⟨k.1.next hc u, k.2.1, (congrArg (·.live) x).trans k.2.2⟩, funext add⟩

theorem Guide.run (runs : Stands C Cs cap v key) (f : Fine C C' Cs R ε ε') (shut : Shut C Cs v g ν)
    (hZ : pt → ∀ n, (∀ a ∈ C, Z n a = 0) ∧ ∑ a, Z n a = target C v (nameOf 0 n)) :
    All h (coordinate C Cs v named ν msg msg') (({}, {}), 0) fun o t => BothServed H key t.1.2 (trueNoise C v t.2) t.book v msg msg' o ∧
      (pt → Tame v H key msg msg' → i₀ + 1 < v.stock → BothMet H key t.1.2 (trueNoise C v t.2) v i₀ o) := by
  obtain ⟨ok, -, -, fit, -, -, hc, test⟩ := id runs
  rw [coordinate]
  refine All.bind (M := fun k t => k = some key.pub ∧ t = (({ book := { key := some key.pub, keyed := True }, key := named }, {}), 0))
    (G.all (all_moved (fun _ _ _ e => by cases e) fun r hr => ?_)) ?_
  · rw [move, fixed_bind, fixed_booked, Book.step, if_neg not_false, lawWith_map, law_vault] at hr
    simp only [wired, Stays, if_true, Vault.answer, if_pos test, pure_eq', PMF.pure_map, PMF.pure_bind, fixed_pure] at hr
    rw [(PMF.mem_support_pure_iff _ _).1 hr]; exact ⟨rfl, rfl⟩
  rintro _ _ ⟨rfl, rfl⟩
  refine All.bind (M := fun _ t => Early key v named t ∧ t.book.made = ∅ ∧ t.book.salts = 0) (G.all (all_call rfl (by trivial) fun z hz => ?_)) fun _ s₁ k₁ => ?_
  · rw [Book.act, if_pos rfl] at hz
    rw [mem_lawWith_pure.1 hz]
    exact ⟨⟨rfl, by simp [State.put, State.book], rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩
  refine (G.all (round_join (book := State.book) (G := fun _ _ t => Early key v named t ∧ t.book.made = ∅) (fun d j rest out t sp k z => ?_) ⟨k₁.1, k₁.2.1⟩
    fun j _ => congrFun k₁.2.2 j)).bind fun _ s₂ k₂ => ?_
  · have hj := mem_sdiff.1 (split_list sp).1
    refine All.bind (M := fun _ w => w = t.put { t.book with salts := update t.book.salts j 1, newest := update t.book.newest j (some 1) } t.1.2)
      (all_call k.1.key (by trivial) fun y hy => ?_) ?_
    · rw [act_draw hj.2 z] at hy; rw [mem_lawWith_pure.1 hy]
    intro _ w e
    refine All.map (all_call (s := w) (x := .join j 0) (e ▸ k.1.key) trivial fun y hy => ?_)
    rw [act_join (x := v.order) (e ▸ k.1.order) fit hj.1 (by rw [e]; exact update_self ..)] at hy
    rw [mem_lawWith_pure.1 hy, e]
    exact ⟨⟨⟨k.1.key, k.1.order, k.1.points, k.1.handed, k.1.named, k.1.tries, k.1.note, k.1.shifts⟩, k.2⟩, rfl⟩
  refine (G.kits k₂.1.1 k₂.1.2).bind fun _ s₃ k₃ => (G.nonces k₃.1 k₃.2.2.1).bind fun _ s₄ ⟨e₄, l₄, m₄, q₄, n₄⟩ => ?_
  refine (G.hands f fit hc ⟨e₄.key, e₄.order, e₄.points, ⟨fun i hi => (n₄ i hi).1, fun i hi => m₄ (k₃.2.2.2 i hi).1⟩, fun a x => by simp [e₄.handed] at x,
    .inl ⟨e₄.named, e₄.tries, nofun⟩⟩).bind fun handed s₅ ⟨u, hu, ⟨b₅, v₅, l₅⟩, sum⟩ => ?_
  refine (G.all (All.each (Inv := (· = s₅)) (out := fun a x => a ∉ C → x = enrolAt g Cs (pointsOf g C' key named ν s₅.1.2.items a) a v.signers)
    (fun a t e => by subst e; exact ((all_enrol fit b₅ a).mono fun r w k => ⟨k.1, fun c => by rw [k.2 c]; rfl⟩).map) rfl)).bind fun enrolled _ ⟨e, en⟩ => ?_
  subst e
  refine (G.all (each_oracle (out := fun (i : Fin p.most) t => let a := p.keeper (.attempt (nameOf 0 i)) t
    if a ∈ C then fun b => g (.oracle (.show (nameOf 0 i) a b 0)) else (handed a).sealed.1 i t) fun i => each_oracle fun t => ?_)).bind fun shows _ k => ?_
  · dsimp only
    split_ifs
    · refine (all_oracle _).bind fun _ _ k => k.2 ▸ (all_oracle _).bind fun _ _ k' => .pure ⟨funext fun b => ?_, k'.2⟩
      cases b
      exacts [k.1, k'.1]
    · exact .pure ⟨rfl, rfl⟩
  obtain ⟨rfl, rfl⟩ := k
  refine (G.all (each_oracle (out := fun (i : Fin p.most) t => let a := p.keeper (.coin (nameOf 0 i)) t
    if a ∈ C then g (.oracle (.commit (nameOf 0 i) a 0)) else (handed a).sealed.2 i t) fun i => each_oracle fun t => ?_)).bind fun seals s₆ k => ?_
  · dsimp only
    split_ifs
    exacts [all_oracle _, .pure ⟨rfl, rfl⟩]
  obtain ⟨rfl, rfl⟩ := k
  dsimp only
  generalize hT : Tally.mk named ν handed enrolled _ = T
  have hs := congrArg Tally.sealed hT
  have faith : Faithful g C C' Cs key s₆.1.2.items v T u := by
    subst hT
    exact ⟨fun a c => v₅ ▸ (hu a).1 c, en, fun i lt t => by simp only [beyond_lt _ lt], fun i lt t => by simp only [beyond_lt _ lt], fun a i => (hu a).2.1 i⟩
  obtain rfl : handed = T.handed := by rw [← hT]
  obtain rfl : ν = T.ν := by rw [← hT]
  dsimp only at hs
  rw [hs]
  refine (G.all (round_take (s₀ := T.sealed) (c := fun i => committed v.digits key.1.2 0 ((p.narrow (nameOf 0 i)).toList.map fun a =>
      if a ∈ C then image key.1.2 (v.help i a) else (T.gift (nameOf 0 i) a).2.1)) (book := State.book) (G := fun _ _ t => t.1.2 = s₆.1.2 ∧ t.2 = s₆.2 ∧ t.book.orders 0 = some v.order)
    (fun d j rest out t sp k hk li => ?_) ⟨rfl, rfl, b₅.order⟩ b₅.key b₅.order fun j hj => by rw [l₅, l₄, k₃.2.1]; exact k₂.2 j hj)).bind fun _ s₇ ⟨k₇, st⟩ => ?_
  · refine (all_take hk k.2.2 ?_ fun _ c => act_take li c).mono fun _ _ e => e ▸ ⟨k, rfl⟩
    rw [sum_filter]
    refine sum_congr rfl fun a _ => ?_
    by_cases c : a ∈ C
    · rw [if_neg (not_not.2 c), if_pos c]
    · rw [if_pos c, if_neg c, faith.own fit c, faith.mac c (split_list sp).1]
  replace sum (n) : s₆.2 (nameOf 0 n) = ∑ a, beyond (u a) n := by rw [sum, e₄.note]; exact zero_add _
  have sh : s₇.1.2.shifts = fun _ => none := by rw [k₇.1, v₅, e₄.shifts]
  refine (listsRun p _ _ _ _ _ _ H key _ _ C Cs cap v _ _ (trueNoise C v s₆.2) msg msg' s₇ (G.meets (Calm.meets (y₀ := s₆.2) faith fit f shut fun n _ => sum n)) runs
    (fun i hi => ⟨?_, ?_, ?_⟩) ⟨⟨by rw [k₇.1], k₇.2.1, fun j hj => (st.held j hj).2.2⟩, fun _ z y hy => by simp [sh] at hy⟩ sh st).mono fun o t k => ?_
  · rw [List.length_map, length_toList]; exact (ok.base.panels _).2 0
  · exact (faith.terms fit ok hi).trans (by rw [← sum]; rfl)
  · exact modq_add _ _
  obtain ⟨⟨iv, still⟩, -, k⟩ := k
  obtain ⟨a, b⟩ := k t.1.2 iv.1 rfl
  rw [iv.2.1]
  refine ⟨a, fun q tame hi => b i₀ tame hi (quiet_of hi (still q) (fun n hn => ?_) (fun n hn => ?_) fun n hn => ?_)⟩
  · have : s₆.2 (nameOf 0 n) = target C v (nameOf 0 n) := by
      rw [sum, ← (hZ q n).2]
      refine sum_congr rfl fun a _ => ?_
      by_cases c : a ∈ C
      · rw [(hZ q n).1 a c]; exact Prod.ext (((hu a).2.1 n).1 fun x => (mem_sdiff.1 x).2 c) (((hu a).2.1 n).2 fun x => (mem_sdiff.1 x).2 c)
      · exact (hu a).2.2 q c n hn
    rw [trueNoise, this]; exact Prod.ext (target_add _).1 (target_add _).2
  · rw [iv.1, v₅]; exact (n₄ n hn).2 q
  · rw [iv.1, v₅, q₄]; exact (k₃.2.2.2 n hn).2 q

end OutsideTables.Wire.Calm
