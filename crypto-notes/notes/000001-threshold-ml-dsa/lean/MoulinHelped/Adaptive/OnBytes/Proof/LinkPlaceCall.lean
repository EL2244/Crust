-- Counterpart under static corruption: `MoulinHelped.Proof.LinkPlaceCall`.
import MoulinHelped.Adaptive.OnBytes.Proof.LinkPlaceCore
open MoulinMajority Moulin
noncomputable section
namespace MoulinHelped.Adaptive.OnBytes.Linking.Place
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
variable {S : Place → Place → Prop} {Fl : Finset (Party G)} {K : List (SessionId G)} {O : Place → Ent G → Prop} {U D : Place → Prop} {t : Tri G} {k : Kit G} {g : Fixed} {x : Vault G}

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
  s.pairs <+: r.2.pairs ∧ s.names <+: r.2.names ∧ (Counted s → Counted r.2) ∧ (r.2.shownPairs = s.shownPairs ∧ r.2.shownKems = s.shownKems) ∧
  match y, r with | .seed, r => r.1 = s.names.length ∧ r.2.names = s.names ++ [.inl s.names.length] | _, _ => True
theorem counted_snoc {s s' : HiddenStore G} {e} (n : s'.names = s.names ++ [e]) (h : Counted s)
    (he : ∀ c, e = .inl c → c ≤ s.names.length) (m : ∀ y ∈ s'.made, y ∈ s.made ∨ y.2 ≤ s.names.length) : Counted s' := by
  refine ⟨fun c q => ?_, fun y q => ?_⟩ <;> rw [n, List.length_append, List.length_singleton]
  · rw [n, List.mem_append, List.mem_singleton] at q
    exact q.elim (fun q => (h.1 c q).trans (Nat.lt_succ_self _)) fun q => Nat.lt_succ_of_le (he c q.symm)
  · exact (m y q).elim (fun q => (h.2 y q).trans (Nat.lt_succ_self _)) Nat.lt_succ_of_le
theorem note_eq (s : HiddenStore G) (n x) : ∃ hd ps so, s.note n x = { s with hedge := hd, pos := ps, sources := so } := by
  unfold HiddenStore.note HiddenStore.source; split_ifs <;> exact ⟨_, _, _, rfl⟩
theorem note_fixed (s : HiddenStore G) (F n x) : HiddenStore.note { s with fixed := F } n x = { s.note n x with fixed := F } := by
  unfold HiddenStore.note; by_cases q : 2 ^ 25 < s.pos + n
  · simp only [if_pos q]; rfl
  · simp only [if_neg q]
theorem calm (s : HiddenStore G) {y : SecretCall G} (free : y.kept = false) : Leaves (Calm s y) (s.answer k y) := by
  have still {γ : Type} {y : SecretCall G} (p : Sh γ) (f : γ → y.Reply) (ne : ¬ y matches .seed) : Leaves (Calm s y) ((fun u => (f u, s)) <$> p) :=
    leaves_map _ fun _ => ⟨rfl, rfl, List.prefix_rfl, List.prefix_rfl, id, ⟨rfl, rfl⟩, by cases y <;> simp_all⟩
  have noted {y : SecretCall G} {b : y.Reply} {s₁ : HiddenStore G} (n x) (h : Calm s y (b, s₁)) : Calm s y (b, s₁.note n x) := by
    obtain ⟨_, _, _, e⟩ := note_eq s₁ n x; rw [e]; cases y <;> exact h
  cases y with
  | ask f => exact still _ _ nofun
  | hash y => exact still _ _ nofun
  | hedge | source => exact ⟨rfl, rfl, List.prefix_rfl, List.prefix_rfl, id, ⟨rfl, rfl⟩, trivial⟩
  | nonce => exact leaves_map _ fun _ => noted (y := .nonce) _ _ ⟨rfl, rfl, List.prefix_rfl, List.prefix_rfl, id, ⟨rfl, rfl⟩, trivial⟩
  | seed => exact noted (y := .seed) _ _ ⟨rfl, rfl, List.prefix_rfl, List.prefix_append .., fun h => counted_snoc rfl h (by simp) fun _ => .inl, ⟨rfl, rfl⟩, rfl, rfl⟩
  | enc h =>
    rcases h with h | h
    · simp only [HiddenStore.answer]
      cases s.owner with
      | none => exact ⟨rfl, rfl, List.prefix_rfl, List.prefix_rfl, id, ⟨rfl, rfl⟩, trivial⟩
      | some o =>
        refine leaves_map _ fun _ => noted (y := .enc (.inl h)) _ _ ?_
        split_ifs <;> exact ⟨rfl, rfl, List.prefix_rfl, List.prefix_rfl, id, ⟨rfl, rfl⟩, trivial⟩
    · exact leaves_map _ fun _ => noted (y := .enc (.inr h)) _ _ ⟨rfl, rfl, List.prefix_rfl, List.prefix_rfl, id, ⟨rfl, rfl⟩, trivial⟩
  | pair h ct n a b =>
    simp only [HiddenStore.answer]; split
    · simp only [_root_.map_bind, map_pure]
      exact leaves_bind (leaves_true _) fun _ _ => leaves_bind (leaves_true _) fun _ _ =>
        ⟨rfl, rfl, List.prefix_append .., List.prefix_rfl, id, ⟨rfl, rfl⟩, trivial⟩
    · split_ifs
      · exact ⟨rfl, rfl, List.prefix_append .., List.prefix_rfl, id, ⟨rfl, rfl⟩, trivial⟩
      · rw [Functor.map_map]
        exact leaves_map _ fun _ => ⟨rfl, rfl, List.prefix_append .., List.prefix_rfl, id, ⟨rfl, rfl⟩, trivial⟩
  | outside => exact still _ _ nofun
  | run n y =>
    simp only [HiddenStore.answer]; split
    · rw [Functor.map_map]
      exact leaves_map _ fun _ => ⟨rfl, rfl, List.prefix_rfl, List.prefix_append .., fun h => counted_snoc rfl h nofun fun _ => .inl, ⟨rfl, rfl⟩, trivial⟩
    · next c _ =>
      have b (h : Counted s) : (s.made.lookup (c, encode y)).getD s.names.length ≤ s.names.length := by
        cases l : s.made.lookup (c, encode y) with
        | none => rfl
        | some e => exact (h.2 _ (mem_of_lookup l)).le
      split_ifs
      · rw [Functor.map_map]
        exact leaves_map _ fun _ => ⟨rfl, rfl, List.prefix_rfl, List.prefix_append .., fun h => counted_snoc rfl h nofun fun _ => .inl, ⟨rfl, rfl⟩, trivial⟩
      · exact ⟨rfl, rfl, List.prefix_rfl, List.prefix_append .., fun h => counted_snoc rfl h (fun _ q => Sum.inl.inj q ▸ b h)
          fun z m => (List.mem_append.1 m).imp_right fun m => by rw [List.mem_singleton.1 m]; exact b h, ⟨rfl, rfl⟩, trivial⟩
  | tag => exact leaves_map _ fun _ => ⟨rfl, rfl, List.prefix_rfl, List.prefix_rfl, id, ⟨rfl, rfl⟩, trivial⟩
  | check =>
    simp only [HiddenStore.answer]; split_ifs
    · exact ⟨rfl, rfl, List.prefix_rfl, List.prefix_rfl, id, ⟨rfl, rfl⟩, trivial⟩
    · exact still _ _ nofun
  | commitHash => exact still _ _ nofun
  | refused n x =>
    rcases x with x | ⟨y, h⟩
    · simp only [HiddenStore.answer]; cases x.input
      exacts [⟨rfl, rfl, List.prefix_rfl, List.prefix_rfl, id, ⟨rfl, rfl⟩, trivial⟩, still (y := .refused n (.inl x)) _ _ nofun]
    · exact still _ _ nofun
  | _ => cases free
theorem elim_map {A B C : Type} {f : B → C} (o : Option A) {p : Sh C} {p' : Sh B} {q : A → Sh C} {q' : A → Sh B} (h : p = f <$> p')
    (h' : ∀ a, q a = f <$> q' a) : o.elim p q = f <$> o.elim p' q' := by cases o; exacts [h, h' _]
theorem answer_free (c : Core S Fl K O U D t) {y : SecretCall G} (free : y.kept = false) :
    t.2.1.answer k y = (fun r => (r.1, { r.2 with fixed := t.2.1.fixed })) <$> t.1.answer k y := by
  have a := c.ask
  have b (e : ℕ ⊕ Bytes) (key : Bool) (y) : t.2.1.gAt e (if key then "key" else "seed") y = t.1.gAt e (if key then "key" else "seed") y := by
    rcases e with e | e
    · refine c.own (.inr fun q => (c.lab _ q).2 ?_) (c.free_of (.inr (show (2 : Fin 4) ≠ 1 by decide)))
      cases key
      · exact List.mem_map.2 ⟨"seed", by simp, rfl⟩
      · exact List.mem_map.2 ⟨"key", by simp, rfl⟩
    · exact a (.g _ _)
  have o (e y) : t.2.1.own (1, e, label "run", y) = t.1.own (1, e, label "run", y) :=
    c.own (.inr fun q => (c.lab _ q).2 (List.mem_map.2 ⟨"run", by simp, rfl⟩)) fun q u => absurd (List.inj_on_of_nodup_map Byte.labels_apart (by decide) (by decide) (c.shift _ q u).1.2.1) (by decide)
  obtain ⟨s, s', μ⟩ := t
  have same := c.same
  simp only at same a b o ⊢
  generalize s'.fixed = F at same
  subst same
  have pa (i e w y) : HiddenStore.prfAt { s with fixed := F } i e w y = s.prfAt i e w y := by
    rcases e with e | e
    exacts [rfl, a (.prf _ _ _)]
  have ka (e y) : HiddenStore.kemAt { s with fixed := F } e y = s.kemAt e y := by
    rcases e with e | e
    · simp only [HiddenStore.kemAt, Sum.elim_inl, a]; rfl
    · exact a (.prf _ _ _)
  cases y with
  | ask f => simp only [HiddenStore.answer, a, Functor.map_map]
  | commitHash n key y => simp only [HiddenStore.answer, b, Functor.map_map]
  | nonce => simp only [HiddenStore.answer, Functor.map_map, note_fixed]
  | seed => exact congrArg (fun u => pure (_, u)) (note_fixed { s with names := s.names ++ [.inl s.names.length], namesOf := s.namesOf ++ [s.owner] } F ..)
  | enc h =>
    have nf (a b c n x) : HiddenStore.note { s with fixed := F, kems := a, cts := b, caps := c } n x =
        { HiddenStore.note { s with kems := a, cts := b, caps := c } n x with fixed := F } := note_fixed { s with kems := a, cts := b, caps := c } F n x
    rcases h with h | h
    · simp only [HiddenStore.answer]
      refine elim_map _ rfl fun g => ?_
      rw [Functor.map_map]
      refine congrArg (· <$> _) (funext fun m => ?_)
      have e : HiddenStore.May k { s with fixed := F } g h = s.May k g h := rfl
      by_cases q : s.May k g h
      · simp only [e, if_pos q, nf]
      · simp only [e, if_neg q, note_fixed]
    · simp only [HiddenStore.answer, Functor.map_map, nf]
  | pair h ct n x y =>
    have d : HiddenStore.dec k { s with fixed := F } h ct = s.dec k h ct := rfl
    have k1 (P e y) : HiddenStore.kemAt { s with fixed := F, pairsOf := P } e y = s.kemAt e y := ka e y
    have k2 (P e y) : HiddenStore.kemAt { s with pairsOf := P } e y = s.kemAt e y := rfl
    have h1 (P) : HiddenStore.hiddenKem { s with fixed := F, pairsOf := P } n = s.hiddenKem n := rfl
    have h2 (P) : HiddenStore.hiddenKem { s with pairsOf := P } n = s.hiddenKem n := rfl
    simp only [HiddenStore.answer, d, k1, k2, h1, h2]
    cases s.hiddenKem n with
    | none => simp only [_root_.map_bind, map_pure]
    | some a =>
      by_cases q : ∃ c', s.dec k h ct = .inl c' ∧ c' ∉ s.shownKems ∧ ((c', encode y), .inl a, encode x) ∈ s.edges
      · simp only [map_pure, if_pos q]
      · simp only [Functor.map_map, if_neg q]
  | run n y =>
    have p1 (P i e w y) : HiddenStore.prfAt { s with fixed := F, namesOf := P } i e w y = s.prfAt i e w y := pa i e w y
    have p2 (P i e w y) : HiddenStore.prfAt { s with namesOf := P } i e w y = s.prfAt i e w y := by cases e <;> rfl
    have o1 (P e y) : HiddenStore.own { s with fixed := F, namesOf := P } (1, e, label "run", y) = s.own (1, e, label "run", y) := o e y
    have o2 (P y) : HiddenStore.own { s with namesOf := P } y = s.own y := rfl
    simp only [HiddenStore.answer, p1, p2, o1, o2]
    cases s.pairs.getD n (.inr []) with
    | inr e => simp only [Functor.map_map]
    | inl e =>
      by_cases q : e ∈ s.shownPairs.map (·.1)
      · simp only [if_pos q, Functor.map_map]
      · simp only [if_neg q, map_pure]
  | check => simp only [HiddenStore.answer, pa]; split_ifs <;> simp only [Functor.map_map, map_pure]
  | outside h ct y =>
    have d : HiddenStore.dec k { s with fixed := F } h ct = s.dec k h ct := rfl
    simp only [HiddenStore.answer, d, ka, Functor.map_map]
  | hash | tag => simp only [HiddenStore.answer, pa, Functor.map_map]
  | hedge | source => rfl
  | refused n x =>
    rcases x with x | ⟨y, h⟩
    · simp only [HiddenStore.answer]
      cases x.input
      · rfl
      · cases s.names.getD n (.inr []) <;> simp only [Option.elim, Sum.elim, HiddenStore.gAt, a, pa, Functor.map_map]
    · simp only [HiddenStore.answer, pa, Functor.map_map]
  | _ => cases free
theorem Core.calm (c : Core S Fl K O U D t) {s : HiddenStore G} (f : s.fixed = t.1.fixed) (w : s.disclosed = t.1.disclosed) (v : s.shownPairs = t.1.shownPairs) :
    Core S Fl K O U D (s, { s with fixed := t.2.1.fixed }, t.2.2) :=
  ⟨rfl, fun p n => by simpa only [Shown, f, w, v] using c.look p n, by simpa only [f] using c.held, c.keys, by simpa only [f] using c.free,
    by simpa only [f] using c.used, by simpa only [f] using c.good, c.lab,
    fun p q o => ⟨by simpa only [Shown, w, v] using (c.shift p q o).1, (c.shift p q o).2.of (by rw [f]) rfl fun _ _ h => by rw [f]; exact h⟩⟩
theorem plain_eq (s : HiddenStore G) {y : SecretCall G} (h : ¬ y matches .disclose .. | .fall ..) : plain k s y = s.answer k y := by
  cases y <;> first | rfl | simp at h
theorem sim_free {y : SecretCall G} (free : y.kept = false) (s : HiddenStore G) :
    Sim k g x (safely y) (safely y) (fun t => Core S Fl K O U D t ∧ t.1 = s) fun b b' t => b = b' ∧ Core S Fl K O U D t ∧ Calm s y (b, t.1) :=
  .atom fun t ⟨c, e⟩ F F' h => by
    rw [plain_eq _ (by cases y <;> simp_all [SecretCall.kept]), answer_free c free]
    simp only [fixed_map, avg_map]
    rw [avg_comm]
    refine avg_le_avg fun r m => ?_
    have q := leaves_fixed _ (calm (k := k) t.1 free) r m
    exact h r.1 r.1 (r.2, _, t.2.2) ⟨rfl, c.calm q.1 q.2.1 q.2.2.2.2.2.1.1, e ▸ q⟩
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
/-- New points of a sampler are stated on the left alone. -/
theorem Core.left (c : Core S Fl K O U D t) {e : ℕ} (new : e ∉ t.1.disclosed.map (·.1)) (none' : ∀ p : Place, p.1 = 2 → p.2.1 = e → t.1.fixed.lookup p = none)
    {E : List (Place × Stated × ℕ)} (onp : ∀ p ∈ E.map (·.1), p.1 = 2 ∧ p.2.1 = e ∧ Side p.2.2.1) (mark : ∀ p ∈ E.map (·.1), D p ∧ U p ∧ ∀ e, ¬ O p e) :
    Core S Fl K O U D ({ t.1 with fixed := t.1.fixed ++ E }, t.2) := by
  refine ⟨c.same, fun p n => ?_, fun p e' z o => ?_, c.keys, fun e' o => c.free e' fun p o' => ?_, fun p => ?_, fun p z => ?_, c.lab,
    fun p q o => ⟨(c.shift p q o).1, (c.shift p q o).2.of (lookup_add (fun m => absurd ((onp p m).1.symm.trans (c.shift p q o).1.1) (by decide))) rfl (grow_snoc ..).2⟩⟩
  · by_cases m : p ∈ E.map (·.1)
    · obtain ⟨h1, h2, -⟩ := onp p m
      exact .inr ⟨((c.look p n).imp_right (·.1)).elim (·.trans (none' p h1 h2)) id,
        fun s => s.elim (fun s => new (h2 ▸ s.2)) fun s => by have := s.1; rw [h1] at this; exact absurd this (by decide), .inr (mark p m).1⟩
    · simpa only [lookup_add m] using c.look p n
  · rw [lookup_add fun m => (mark p m).2.2 e' o]; exact c.held p e' z o
  · have := o p o'; rwa [lookup_add fun m => (mark p m).2.2 e' o'] at this
  · by_cases m : p ∈ E.map (·.1)
    · exact fun _ => .inl (mark p m).2.1
    · simpa only [lookup_add m] using c.used p
  · by_cases m : p ∈ E.map (·.1)
    · exact fun _ => .inl (onp p m).2.2
    · simpa only [lookup_add m] using c.good p z
/-- New points of a sampler are stated on both sides. -/
theorem Core.both (c : Core S Fl K O U D t) {e : ℕ} (none' : ∀ p : Place, p.1 = 2 → p.2.1 = e → t.1.fixed.lookup p = none)
    {E : List (Place × Stated × ℕ)} (onp : ∀ p ∈ E.map (·.1), p.1 = 2 ∧ p.2.1 = e ∧ Side p.2.2.1) (mark : ∀ p ∈ E.map (·.1), U p ∧ ∀ e, ¬ O p e) :
    Core S Fl K O U D ({ t.1 with fixed := t.1.fixed ++ E }, { t.2.1 with fixed := t.2.1.fixed ++ E }, t.2.2) := by
  refine ⟨by rw [c.same], fun p ns => ?_, fun p e' z o => ?_, c.keys, fun e' o => c.free e' fun p o' => ?_, fun p => ?_, fun p z => ?_, c.lab,
    fun p q o => ⟨(c.shift p q o).1, (c.shift p q o).2.of (lookup_add (fun m => absurd ((onp p m).1.symm.trans (c.shift p q o).1.1) (by decide))) (lookup_add (fun m => absurd ((onp p m).1.symm.trans (c.shift p q o).1.1) (by decide))) (grow_snoc ..).2⟩⟩
  · by_cases m : p ∈ E.map (·.1)
    · obtain ⟨h1, h2, -⟩ := onp p m
      have n := none' p h1 h2
      have n' : t.2.1.fixed.lookup p = none := ((c.look p ns).imp_right (·.1)).elim (·.trans n) id
      exact .inl (by simp only [List.lookup_append, n, n'])
    · simpa only [lookup_add m] using c.look p ns
  · rw [lookup_add fun m => (mark p m).2 e' o]; exact c.held p e' z o
  · have := o p o'; rwa [lookup_add fun m => (mark p m).2 e' o'] at this
  · by_cases m : p ∈ E.map (·.1)
    · exact fun _ => .inl (mark p m).1
    · simpa only [lookup_add m] using c.used p
  · by_cases m : p ∈ E.map (·.1)
    · exact fun _ => .inl (onp p m).2.2
    · simpa only [lookup_add m] using c.good p z
theorem sim_dith (c : Core S Fl K O U D t) {n e : ℕ} {y : List Bytes} {r : Row} (hn : t.1.names[n]? = some (.inl e))
    (new : e ∉ t.1.disclosed.map (·.1)) (none' : ∀ p : Place, p.1 = 2 → p.2.1 = e → t.1.fixed.lookup p = none)
    (mark : ∀ d, ∀ p ∈ ((Disclosure.dither y r d).points e).map (·.1), D p ∧ U p ∧ ∀ e, ¬ O p e) :
    Sim k g x (safely (.dither n y r)) (sample ((unif (Fin 8 → Stream)).map fun v => ditherOf r (nth v))) (· = t)
      fun d d' t₁ => d = d' ∧ Core S Fl K O U D t₁ ∧ t₁.1 = { t.1 with fixed := t.1.fixed ++ (Disclosure.dither y r d).points e } ∧
        ∀ p ∈ (Disclosure.dither y r d).points e, t₁.1.fixed.lookup p.1 = some p.2 := .lone fun t' q F F' h => by
  subst q
  have hn' : t'.1.names.getD n (.inr []) = .inl e := by rw [List.getD_eq_getElem?_getD, hn]; rfl
  simp only [plain, HiddenStore.answer, hn']
  rw [if_pos ⟨e, rfl, new, none' _ rfl rfl⟩, avg_comm]
  simp only [fixed_map, fixed_sample, avg_map (PMF.map _ _), Sum.getLeft?_inl, Option.getD_some]
  refine avg_mono _ fun d => h d d (_, t'.2) ⟨rfl, c.left new none' (fun p m => ?_) (mark d), rfl, fun p m => ?_⟩
  · obtain ⟨z, m₀, rfl⟩ := List.mem_map.1 m
    exact ⟨(dith_point m₀).1, (dith_point m₀).2.1, List.mem_map.2 ⟨"dither", by simp, (dith_point m₀).2.2.1.symm⟩⟩
  · obtain ⟨b, m', l⟩ := lookup_mem (List.mem_map_of_mem (f := (·.1)) m)
    obtain ⟨h1, h2, -⟩ := dith_point m
    simp only [List.lookup_append, none' _ h1 h2, l, Option.none_or]
    rw [dith_one m m' rfl]
theorem sim_show (c : Core S Fl K O U D t) {n : ℕ} {l : List Disclosure}
    (agree : ∀ e, t.1.names[n]? = some (.inl e) → (∀ p ∈ l.flatMap (·.points e), t.1.fixed.lookup p.1 = some p.2) ∧
      ∀ p : Place, p.1 = 2 → p.2.1 = e → (∃ e', O p e') ∨ D p → t.1.fixed.lookup p = none ∨ p ∈ (l.flatMap (·.points e)).map (·.1)) :
    Sim k g x (safely (.disclose n [])) (safely (.disclose n l)) (· = t) fun b b' t₁ => b = b' ∧ Core S Fl K O U D t₁ ∧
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
  have shw (p q) (o : S p q) : p.1 = 1 ∧ p.2.2.1 = label "pad" ∧ ¬ Shown { t'.1 with disclosed := t'.1.disclosed ++ [(e, b)] } p ∧ ∀ e', ¬ O p e' := by
    obtain ⟨⟨a1, a2, a3, a4⟩, -⟩ := c.shift p q o
    refine ⟨a1, a2, fun s => ?_, a4⟩
    rcases s with ⟨s1, -⟩ | s
    · exact absurd (s1.symm.trans a1) (by decide)
    · exact a3 (.inr s)
  have two {p : Place} (m : p ∈ (l.flatMap (·.points e)).map (·.1)) : p.1 = 2 := by
    obtain ⟨z, m₁, rfl⟩ := List.mem_map.1 m; obtain ⟨f, -, m₂⟩ := List.mem_flatMap.1 m₁
    cases f <;> obtain ⟨_, -, rfl⟩ := List.mem_map.1 m₂ <;> rfl
  refine ⟨by rw [c.same], fun p ns => ?_, c.held, c.keys, c.free, c.used, c.good, c.lab,
    fun p q o => ⟨shw p q o, (c.shift p q o).2.of rfl (lookup_add fun m => absurd ((two m).symm.trans (c.shift p q o).1.1) (by decide)) fun _ _ h => h⟩⟩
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
    · refine .inr ⟨u.1, fun s => s.elim (fun s => ?_) fun s => u.2.1 (.inr s), u.2.2⟩
      have := s.2
      simp only [List.map_append, List.mem_append, List.map_cons, List.map_nil, List.mem_singleton] at this
      exact this.elim (fun a => u.2.1 (.inl ⟨s.1, a⟩)) fun a => w ⟨s.1, a⟩
theorem wide_point {c v p} (m : p ∈ (Disclosure.wide v).points c) :
    ∃ j, p = ((2, c, label "draw", encode [text "wide", le 2 j]), .wide c v, j) ∧ j < 4 := by
  obtain ⟨j, m₀, rfl⟩ := List.mem_map.1 m; exact ⟨j, rfl, List.mem_range.1 m₀⟩
theorem wide_on {c v p} (m : p ∈ ((Disclosure.wide v).points c).map (·.1)) : p.1 = 2 ∧ p.2.1 = c ∧ Side p.2.2.1 := by
  obtain ⟨z, m₀, rfl⟩ := List.mem_map.1 m
  obtain ⟨j, rfl, -⟩ := wide_point m₀
  exact ⟨rfl, rfl, List.mem_map.2 ⟨"draw", by simp, rfl⟩⟩
theorem wide_one {c v p p'} (m : p ∈ (Disclosure.wide v).points c) (m' : p' ∈ (Disclosure.wide v).points c) (e : p.1 = p'.1) : p = p' := by
  obtain ⟨j, rfl, l⟩ := wide_point m; obtain ⟨j', rfl, l'⟩ := wide_point m'
  simp only [Prod.mk.injEq, true_and] at e
  rw [show [text "wide", le 2 j] = [text "wide"] ++ [le 2 j] from rfl, show [text "wide", le 2 j'] = [text "wide"] ++ [le 2 j'] from rfl] at e
  simp only [encode_form, List.flatMap_append, List.append_cancel_left_eq] at e
  have := Byte.encode_inj [le 2 j] [le 2 j'] (Byte.small_lt (by simp [encode_form, Byte.le_length]; decide)) (by rw [encode_form, encode_form]; exact e)
  rw [Byte.le_inj (n := 2) (by omega) (by omega) (List.singleton_injective this)]
/-- The left store draws and states the wide masks, and the right side draws them apart. -/
theorem sim_wide (c : Core S Fl K O U D t) {n e : ℕ} (hn : t.1.names[n]? = some (.inl e))
    (new : e ∉ t.1.disclosed.map (·.1)) (none' : ∀ p : Place, p.1 = 2 → p.2.1 = e → t.1.fixed.lookup p = none)
    (mark : ∀ v, ∀ p ∈ ((Disclosure.wide v).points e).map (·.1), D p ∧ U p ∧ ∀ e, ¬ O p e) :
    Sim k g x (safely (.wide n)) (sample ((unif (Fin 4 → Stream)).map MoulinMajority.wideOf)) (· = t)
      fun v v' t₁ => v = v' ∧ Core S Fl K O U D t₁ ∧ t₁.1 = { t.1 with fixed := t.1.fixed ++ (Disclosure.wide v).points e } ∧
        ∀ p ∈ (Disclosure.wide v).points e, t₁.1.fixed.lookup p.1 = some p.2 := .lone fun t' q F F' h => by
  subst q
  have hn' : t'.1.names.getD n (.inr []) = .inl e := by rw [List.getD_eq_getElem?_getD, hn]; rfl
  simp only [plain, HiddenStore.answer, hn']
  rw [if_pos ⟨e, rfl, new, none' _ rfl rfl⟩, avg_comm]
  simp only [fixed_map, fixed_sample, avg_map (PMF.map _ _), Sum.getLeft?_inl, Option.getD_some]
  refine avg_mono _ fun d => h d d (_, t'.2) ⟨rfl, c.left new none' (fun p m => wide_on m) (mark d), rfl, fun p m => ?_⟩
  obtain ⟨b, m', l⟩ := lookup_mem (List.mem_map_of_mem (f := (·.1)) m)
  obtain ⟨h1, h2, -⟩ := wide_on (List.mem_map_of_mem (f := (·.1)) m)
  simp only [List.lookup_append, none' _ h1 h2, l, Option.none_or]
  rw [wide_one m m' rfl]
/-- Both stores draw and state the same wide masks. -/
theorem wide_both (c : Core S Fl K O U D t) {n e : ℕ} (hn : t.1.names[n]? = some (.inl e))
    (new : e ∉ t.1.disclosed.map (·.1)) (none' : ∀ p : Place, p.1 = 2 → p.2.1 = e → t.1.fixed.lookup p = none)
    (mark : ∀ v, ∀ p ∈ ((Disclosure.wide v).points e).map (·.1), U p ∧ ∀ e, ¬ O p e) :
    Sim k g x (safely (.wide n)) (safely (.wide n)) (· = t)
      fun v v' t₁ => v = v' ∧ Core S Fl K O U D t₁ ∧ t₁.2.2 = t.2.2 ∧ t₁.1 = { t.1 with fixed := t.1.fixed ++ (Disclosure.wide v).points e } := .atom fun t' q F F' h => by
  subst q
  have hn' : t'.1.names.getD n (.inr []) = .inl e := by rw [List.getD_eq_getElem?_getD, hn]; rfl
  have nm : t'.2.1.names = t'.1.names := by rw [c.same]
  have n0 := none' (2, e, label "draw", encode [text "wide", le 2 0]) rfl rfl
  have n1 := ((c.look (2, e, label "draw", encode [text "wide", le 2 0]) (c.free_of (.inr (show (2 : Fin 4) ≠ 1 by decide)))).imp_right (·.1)).elim (·.trans n0) id
  simp only [plain, HiddenStore.answer, hn', nm, c.shown]
  rw [if_pos ⟨e, rfl, new, n0⟩, if_pos ⟨e, rfl, new, n1⟩]
  simp only [fixed_map, fixed_sample, avg_map (PMF.map _ _), Sum.getLeft?_inl, Option.getD_some]
  rw [avg_comm]
  refine avg_mono _ fun v => ?_
  have := h v v (_, _, t'.2.2) ⟨rfl, c.both none' (fun p m => wide_on m) (mark v), rfl, rfl⟩
  simpa only [nm, c.shown] using this
end MoulinHelped.Adaptive.OnBytes.Linking.Place
