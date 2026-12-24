import MoulinHelped.Proof.LinkPlaceCore
noncomputable section
namespace MoulinHelped.Linking.Place
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
open Common.Hop (val)
open Common (Game)
open Common.Hop (val_ret val_draw val_ask avg_le_avg fixed_bind fixed_map fixed_pure)
open Common.Hop.Key (avg_bind' avg_comm avg_const avg_mono avg_map)
open Moulin.Proof.Box (Ora X)
open scoped ENNReal
open Common.Hop (leaves_bind leaves_map leaves_true)
variable {G : Setup} {β : Type}
variable {S : Place → Place → Prop} {K : List (SessionId G)} {O : Place → Ent G → Prop} {U D : Place → Prop} {t : Tri G} {k : Kit G} {g : Fixed} {x : Vault G}

theorem leaves_fixed {Z : Type} {V : Z → Type} (g : (z : Z) → V z) {P : β → Prop} {p : Prog Z V β} (h : Leaves P p) :
    ∀ r ∈ (fixed g p).support, P r := by
  induction p with
  | ret a => intro r m; obtain rfl := (PMF.mem_support_pure_iff ..).1 m; exact h
  | draw q f ih => intro r m; obtain ⟨b, -, m⟩ := (PMF.mem_support_bind_iff ..).1 m; exact ih b (h b) r m
  | ask z f ih => exact ih _ (h _)
theorem mem_of_lookup {A B : Type} [BEq A] [LawfulBEq A] {l : List (A × B)} {a b} (h : l.lookup a = some b) : (a, b) ∈ l := by
  obtain ⟨l₁, l₂, rfl, -⟩ := List.lookup_eq_some_iff.1 h; simp
def Counted (s : HiddenStore G) : Prop := (∀ c, .inl c ∈ s.names → c < s.names.length) ∧ ∀ y ∈ s.made, y.2 < s.names.length
def Calm (s : HiddenStore G) (y : SecretCall G) (r : y.Reply × HiddenStore G) : Prop := r.2.fixed = s.fixed ∧ r.2.disclosed = s.disclosed ∧
  s.pairs <+: r.2.pairs ∧ s.names <+: r.2.names ∧ (Counted s → Counted r.2) ∧
  match y, r with | .seed, r => r.1 = s.names.length ∧ r.2.names = s.names ++ [.inl s.names.length] | _, _ => True
theorem counted_snoc {s s' : HiddenStore G} {e} (n : s'.names = s.names ++ [e]) (h : Counted s)
    (he : ∀ c, e = .inl c → c ≤ s.names.length) (m : ∀ y ∈ s'.made, y ∈ s.made ∨ y.2 ≤ s.names.length) : Counted s' := by
  refine ⟨fun c q => ?_, fun y q => ?_⟩ <;> rw [n, List.length_append, List.length_singleton]
  · rw [n, List.mem_append, List.mem_singleton] at q
    exact q.elim (fun q => (h.1 c q).trans (Nat.lt_succ_self _)) fun q => Nat.lt_succ_of_le (he c q.symm)
  · exact (m y q).elim (fun q => (h.2 y q).trans (Nat.lt_succ_self _)) Nat.lt_succ_of_le
theorem calm (s : HiddenStore G) {y : SecretCall G} (free : y.kept = false) : Leaves (Calm s y) (s.answer k y) := by
  have still {γ : Type} {y : SecretCall G} (p : Sh γ) (f : γ → y.Reply) (ne : ¬ y matches .seed) : Leaves (Calm s y) ((fun u => (f u, s)) <$> p) :=
    leaves_map _ fun _ => ⟨rfl, rfl, List.prefix_rfl, List.prefix_rfl, id, by cases y <;> simp_all⟩
  cases y with
  | ask f => exact still _ _ nofun
  | hash y => exact still _ _ nofun
  | hedge | source => exact ⟨rfl, rfl, List.prefix_rfl, List.prefix_rfl, id, trivial⟩
  | nonce => exact still _ _ nofun
  | seed => exact ⟨rfl, rfl, List.prefix_rfl, List.prefix_append .., fun h => counted_snoc rfl h (by simp) fun _ => .inl, rfl, rfl⟩
  | enc h =>
    rcases h with h | h
    · simp only [HiddenStore.answer]; split_ifs
      · exact leaves_map _ fun _ => ⟨rfl, rfl, List.prefix_rfl, List.prefix_rfl, id, trivial⟩
      · exact ⟨rfl, rfl, List.prefix_rfl, List.prefix_rfl, id, trivial⟩
    · exact leaves_map _ fun _ => ⟨rfl, rfl, List.prefix_rfl, List.prefix_rfl, id, trivial⟩
  | pair h ct n a b =>
    simp only [HiddenStore.answer]; split
    · simp only [_root_.map_bind, map_pure]
      exact leaves_bind (leaves_true _) fun _ _ => leaves_bind (leaves_true _) fun _ _ =>
        ⟨rfl, rfl, List.prefix_append .., List.prefix_rfl, id, trivial⟩
    · split_ifs <;> exact ⟨rfl, rfl, List.prefix_append .., List.prefix_rfl, id, trivial⟩
  | outside => exact still _ _ nofun
  | run n y =>
    simp only [HiddenStore.answer]; split
    · rw [Functor.map_map]
      exact leaves_map _ fun _ => ⟨rfl, rfl, List.prefix_rfl, List.prefix_append .., fun h => counted_snoc rfl h nofun fun _ => .inl, trivial⟩
    · next c _ =>
      have b (h : Counted s) : (s.made.lookup (c, encode y)).getD s.names.length ≤ s.names.length := by
        cases l : s.made.lookup (c, encode y) with
        | none => rfl
        | some e => exact (h.2 _ (mem_of_lookup l)).le
      exact ⟨rfl, rfl, List.prefix_rfl, List.prefix_append .., fun h => counted_snoc rfl h (fun _ q => Sum.inl.inj q ▸ b h)
        fun z m => (List.mem_append.1 m).imp_right fun m => by rw [List.mem_singleton.1 m]; exact b h, trivial⟩
  | tag => exact leaves_map _ fun _ => ⟨rfl, rfl, List.prefix_rfl, List.prefix_rfl, id, trivial⟩
  | check =>
    simp only [HiddenStore.answer]; split_ifs
    · exact ⟨rfl, rfl, List.prefix_rfl, List.prefix_rfl, id, trivial⟩
    · exact still _ _ nofun
  | commitHash => exact still _ _ nofun
  | refused n x =>
    rcases x with x | ⟨y, h⟩
    · simp only [HiddenStore.answer]; cases x.input
      exacts [⟨rfl, rfl, List.prefix_rfl, List.prefix_rfl, id, trivial⟩, still (y := .refused n (.inl x)) _ _ nofun]
    · exact still _ _ nofun
  | _ => cases free
def Labels (O : Place → Ent G → Prop) (D : Place → Prop) : Prop :=
  ∀ p, (∃ e, O p e) ∨ D p → p.2.2.1 ≠ label "key" ∧ p.2.2.1 ≠ label "seed"
theorem answer_free (c : Core S K O U D t) (lab : Labels O D) {y : SecretCall G} (free : y.kept = false) :
    t.2.1.answer k y = (fun r => (r.1, { r.2 with fixed := t.2.1.fixed })) <$> t.1.answer k y := by
  have a := c.ask
  have b (e : ℕ ⊕ Bytes) (key : Bool) (y) : t.2.1.gAt e (if key then "key" else "seed") y = t.1.gAt e (if key then "key" else "seed") y := by
    rcases e with e | e
    · refine c.own rfl (.inr fun q => ?_)
      cases key
      · exact (lab _ q).2 rfl
      · exact (lab _ q).1 rfl
    · exact a (.g _ _)
  obtain ⟨s, s', μ⟩ := t
  have same := c.same
  simp only at same a b ⊢
  generalize s'.fixed = F at same
  subst same
  cases y with
  | ask f => simp only [HiddenStore.answer, a, Functor.map_map]
  | commitHash n key y => simp only [HiddenStore.answer, b, Functor.map_map]
  | enc h =>
    rcases h with h | h
    · simp only [HiddenStore.answer]; split_ifs
      · rw [Functor.map_map]
      · rfl
    · simp only [HiddenStore.answer, Functor.map_map]
  | pair h ct n a b =>
    have d : HiddenStore.dec k { s with fixed := F } h ct = s.dec k h ct := rfl
    simp only [HiddenStore.answer, d]; split
    · simp only [_root_.map_bind, map_pure]
    · next c _ =>
      by_cases q : ∃ c', s.dec k h ct = .inl c' ∧ ((c', encode b), .inl c, encode a) ∈ s.edges
      · simp only [map_pure, if_pos q]
      · simp only [map_pure, if_neg q]
  | run n y => simp only [HiddenStore.answer]; split <;> simp only [Functor.map_map, map_pure]
  | check => simp only [HiddenStore.answer]; split_ifs <;> simp only [Functor.map_map, map_pure]
  | hash | nonce | outside | tag => simp only [HiddenStore.answer, HiddenStore.dec, Functor.map_map]
  | hedge | source | seed => rfl
  | refused n x =>
    rcases x with x | ⟨y, h⟩
    · simp only [HiddenStore.answer]
      cases x.input
      · rfl
      · cases s.names.getD n (.inr []) <;> simp only [Option.elim, Sum.elim, HiddenStore.gAt, a, Functor.map_map]
    · simp only [HiddenStore.answer, Functor.map_map]
  | _ => cases free
theorem Core.calm (c : Core S K O U D t) {s : HiddenStore G} (f : s.fixed = t.1.fixed) (w : s.disclosed = t.1.disclosed) :
    Core S K O U D (s, { s with fixed := t.2.1.fixed }, t.2.2) :=
  ⟨rfl, fun p => by simpa only [Shown, f, w] using c.look p, by simpa only [f] using c.held, c.keys, by simpa only [f] using c.free,
    by simpa only [f] using c.used, by simpa only [f] using c.good,
    fun p q o => ⟨(c.shift p q o).1, (c.shift p q o).2.of (by rw [f]) rfl fun _ _ h => by rw [f]; exact h⟩⟩
theorem plain_eq (s : HiddenStore G) {y : SecretCall G} (h : ¬ y matches .disclose ..) : plain k s y = s.answer k y := by
  cases y <;> first | rfl | simp at h
theorem sim_free (lab : Labels O D) {y : SecretCall G} (free : y.kept = false) (s : HiddenStore G) :
    Sim k g x (safely y) (safely y) (fun t => Core S K O U D t ∧ t.1 = s) fun b b' t => b = b' ∧ Core S K O U D t ∧ Calm s y (b, t.1) :=
  .atom fun t ⟨c, e⟩ F F' h => by
    rw [plain_eq _ (by cases y <;> simp_all [SecretCall.kept]), answer_free c lab free]
    simp only [fixed_map, avg_map]
    rw [avg_comm]
    refine avg_le_avg fun r m => ?_
    have q := leaves_fixed _ (calm (k := k) t.1 free) r m
    exact h r.1 r.1 (r.2, _, t.2.2) ⟨rfl, c.calm q.1 q.2.1, e ▸ q⟩
theorem lookup_mem {A B : Type} [BEq A] [LawfulBEq A] {l : List (A × B)} {a} (m : a ∈ l.map (·.1)) : ∃ b, (a, b) ∈ l ∧ l.lookup a = some b := by
  cases e : l.lookup a with
  | none => obtain ⟨y, m₀, rfl⟩ := List.mem_map.1 m; simpa using List.lookup_eq_none_iff.1 e y m₀
  | some b => exact ⟨b, mem_of_lookup e, rfl⟩
theorem lookup_off {A B : Type} [BEq A] [LawfulBEq A] {l : List (A × B)} {a} (m : a ∉ l.map (·.1)) : l.lookup a = none :=
  List.lookup_eq_none_iff.2 fun y q => by simpa using fun e => m (List.mem_map.2 ⟨y, q, e.symm⟩)
theorem lookup_add {A B : Type} [BEq A] [LawfulBEq A] {l l' : List (A × B)} {a} (m : a ∉ l'.map (·.1)) : (l ++ l').lookup a = l.lookup a := by
  rw [List.lookup_append, lookup_off m, Option.or_none]
theorem dith_point {c y r d p} (m : p ∈ (Disclosure.dither y r d).points c) : p.1.1 = 2 ∧ p.1.2.1 = c ∧ p.1.2.2.1 = label "dither" ∧
    ∃ j, p = ((2, c, label "dither", encode (y ++ [le 2 j])), .dither (c, encode y) r d, j) ∧ j < 8 := by
  obtain ⟨j, m₀, rfl⟩ := List.mem_map.1 m; exact ⟨rfl, rfl, rfl, j, rfl, List.mem_range.1 m₀⟩
theorem dith_one {c y r d p p'} (m : p ∈ (Disclosure.dither y r d).points c) (m' : p' ∈ (Disclosure.dither y r d).points c) (e : p.1 = p'.1) : p = p' := by
  obtain ⟨-, -, -, j, rfl, l⟩ := dith_point m; obtain ⟨-, -, -, j', rfl, l'⟩ := dith_point m'
  simp only [Prod.mk.injEq, true_and, encode_form, List.flatMap_append, List.append_cancel_left_eq] at e
  have := Byte.encode_inj [le 2 j] [le 2 j'] (Byte.small_lt (by simp [encode_form, Byte.le_length]; decide)) (by rw [encode_form, encode_form]; exact e)
  rw [Byte.le_inj (n := 2) (by omega) (by omega) (List.singleton_injective this)]
theorem sim_dith (c : Core S K O U D t) {n e : ℕ} {y : List Bytes} {r : Row} (hn : t.1.names[n]? = some (.inl e))
    (new : e ∉ t.1.disclosed.map (·.1)) (none' : ∀ p : Place, p.1 = 2 → p.2.1 = e → t.1.fixed.lookup p = none)
    (mark : ∀ d, ∀ p ∈ ((Disclosure.dither y r d).points e).map (·.1), D p ∧ U p ∧ ∀ e, ¬ O p e) :
    Sim k g x (safely (.dither n y r)) (sample ((unif (Fin 8 → Stream)).map fun v => ditherOf r (nth v))) (· = t)
      fun d d' t₁ => d = d' ∧ Core S K O U D t₁ ∧ t₁.1 = { t.1 with fixed := t.1.fixed ++ (Disclosure.dither y r d).points e } ∧
        ∀ p ∈ (Disclosure.dither y r d).points e, t₁.1.fixed.lookup p.1 = some p.2 := .lone fun t' q F F' h => by
  subst q
  have hn' : t'.1.names.getD n (.inr []) = .inl e := by rw [List.getD_eq_getElem?_getD, hn]; rfl
  simp only [plain, HiddenStore.answer, hn']
  rw [if_pos ⟨e, rfl, new, none' _ rfl rfl⟩, avg_comm]
  simp only [fixed_map, fixed_sample, avg_map (PMF.map _ _), Sum.getLeft?_inl, Option.getD_some]
  refine avg_mono _ fun d => h d d (_, t'.2) ⟨rfl, ?_, rfl, fun p m => ?_⟩
  swap
  · obtain ⟨b, m', l⟩ := lookup_mem (List.mem_map_of_mem (f := (·.1)) m)
    obtain ⟨h1, h2, -⟩ := dith_point m
    simp only [List.lookup_append, none' _ h1 h2, l, Option.none_or]
    rw [dith_one m m' rfl]
  have onp {p : Place} (m : p ∈ ((Disclosure.dither y r d).points e).map (·.1)) : p.1 = 2 ∧ p.2.1 = e ∧ p.2.2.1 = label "dither" := by
    obtain ⟨z, m₀, rfl⟩ := List.mem_map.1 m; exact ⟨(dith_point m₀).1, (dith_point m₀).2.1, (dith_point m₀).2.2.1⟩
  refine ⟨c.same, fun p => ?_, fun p e' z o => ?_, c.keys, fun e' o => c.free e' fun p o' => ?_, fun p => ?_, fun p z => ?_,
    fun p q o => ⟨(c.shift p q o).1, (c.shift p q o).2.of (lookup_add fun m => c.two (onp m).1 q o) rfl (grow_snoc ..).2⟩⟩
  · by_cases m : p ∈ ((Disclosure.dither y r d).points e).map (·.1)
    · obtain ⟨h1, h2, -⟩ := onp m
      exact fun n => .inr ⟨((c.look p n).imp_right (·.1)).elim (·.trans (none' p h1 h2)) id, fun s => new (h2 ▸ s.2), .inr (mark d p m).1⟩
    · simpa only [lookup_add m] using c.look p
  · rw [lookup_add fun m => (mark d p m).2.2 e' o]; exact c.held p e' z o
  · have := o p o'; rwa [lookup_add fun m => (mark d p m).2.2 e' o'] at this
  · by_cases m : p ∈ ((Disclosure.dither y r d).points e).map (·.1)
    · exact fun _ => .inl (mark d p m).2.1
    · simpa only [lookup_add m] using c.used p
  · by_cases m : p ∈ ((Disclosure.dither y r d).points e).map (·.1)
    · exact fun _ => .inl (onp m).2.2
    · simpa only [lookup_add m] using c.good p z
theorem sim_show (c : Core S K O U D t) {n : ℕ} {l : List Disclosure}
    (agree : ∀ e, t.1.names[n]? = some (.inl e) → (∀ p ∈ l.flatMap (·.points e), t.1.fixed.lookup p.1 = some p.2) ∧
      ∀ p : Place, p.1 = 2 → p.2.1 = e → (∃ e', O p e') ∨ D p → t.1.fixed.lookup p = none ∨ p ∈ (l.flatMap (·.points e)).map (·.1)) :
    Sim k g x (safely (.disclose n [])) (safely (.disclose n l)) (· = t) fun b b' t₁ => b = b' ∧ Core S K O U D t₁ ∧
      t₁.1 = { t.1 with disclosed := t₁.1.disclosed } ∧ ∀ e ∈ t₁.1.disclosed.map (·.1), e ∈ t.1.disclosed.map (·.1) ∨ t.1.names[n]? = some (.inl e) :=
  .atom fun t' q F F' h => by
  subst q
  have nm : t'.2.1.names = t'.1.names := by rw [c.same]
  simp only [plain, HiddenStore.answer, nm, c.shown]
  split
  · simp only [fixed_pure, avg_pure]; exact h _ _ t' ⟨rfl, c, rfl, fun _ => .inl⟩
  next e q =>
  have hn : t'.1.names[n]? = some (.inl e) := by
    rw [List.getD_eq_getElem?_getD] at q
    cases w : t'.1.names[n]? with
    | none => rw [w] at q; cases q
    | some z => rw [w] at q; exact congrArg some q
  obtain ⟨ag, all⟩ := agree e hn
  simp only [fixed_map, avg_map, List.flatMap_nil, List.append_nil]
  rw [avg_comm]
  refine avg_mono _ fun b => h b b ({ t'.1 with disclosed := t'.1.disclosed ++ [(e, b)] }, { t'.2.1 with
    names := t'.1.names, disclosed := t'.1.disclosed ++ [(e, b)], fixed := t'.2.1.fixed ++ l.flatMap (·.points e) }, t'.2.2) ⟨rfl, ?_, rfl, fun e' m => ?_⟩
  swap
  · simp only [List.map_append, List.mem_append, List.map_cons, List.map_nil, List.mem_singleton] at m
    exact m.imp_right fun (m : e' = e) => m ▸ hn
  have two {p : Place} (m : p ∈ (l.flatMap (·.points e)).map (·.1)) : p.1 = 2 := by
    obtain ⟨z, m₁, rfl⟩ := List.mem_map.1 m; obtain ⟨f, -, m₂⟩ := List.mem_flatMap.1 m₁
    cases f <;> obtain ⟨_, -, rfl⟩ := List.mem_map.1 m₂ <;> rfl
  refine ⟨by rw [c.same], fun p ns => ?_, c.held, c.keys, c.free, c.used, c.good,
    fun p q o => ⟨(c.shift p q o).1, (c.shift p q o).2.of rfl (lookup_add fun m => c.two (two m) q o) fun _ _ h => h⟩⟩
  by_cases m : p ∈ (l.flatMap (·.points e)).map (·.1)
  · obtain ⟨z, m', w⟩ := lookup_mem m
    have := ag _ m'
    refine .inl ?_
    simp only [List.lookup_append, w] at this ⊢
    rcases c.look p ns with u | u
    · rw [u, this]; rfl
    · rw [u.1, this]; rfl
  · simp only [lookup_add m]
    rcases c.look p ns with u | u
    · exact .inl u
    by_cases w : p.1 = 2 ∧ p.2.1 = e
    · exact .inl (u.1.trans ((all p w.1 w.2 u.2.2).resolve_right m).symm)
    · refine .inr ⟨u.1, fun s => ?_, u.2.2⟩
      have := s.2
      simp only [List.map_append, List.mem_append, List.map_cons, List.map_nil, List.mem_singleton] at this
      exact this.elim (fun a => u.2.1 ⟨s.1, a⟩) fun a => w ⟨s.1, a⟩
end MoulinHelped.Linking.Place
