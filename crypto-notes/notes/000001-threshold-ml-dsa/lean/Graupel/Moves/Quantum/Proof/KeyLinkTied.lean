import Graupel.Moves.Quantum.Proof.KeyLinkCalls
/-! # Each hidden pair key of a run is the name of a handle -/
noncomputable section
namespace Graupel.Reshare.Moves.Named.Link
open Classical Finset Common Common.Hop Graupel.Reshare.Moves.Rare
open Function hiding eval
variable {E : Evaluator} {L : Line} {kem : Kem} {u : ℕ}

section
variable (T : Label L kem.CT → PrfIn kem.CT → Key) (f : Handle u → Key) (v : Vault L kem) (l : List (Mark L kem.CT))
  (J : Party → Party → ℕ) (γ : Ghost L kem (Handle u))
/-- The machine d read the half of a under the capsule c, and wrote its own half beside this value. -/
def Partner (a d : Seat L) (c : kem.CT) (me k : Number) (tid : Digest) (lo hi : kem.CT) : Prop :=
  γ.W (cell (.capsule c a d) (.pair me k tid lo hi)) = none ∧ ∃ c' η, .pair k me tid lo hi = half k me tid c' c k me ∧
    γ.W (cell (.capsule c' d a) (.pair k me tid lo hi)) = some (η, T (.capsule c a d) (.pair me k tid lo hi)) ∧ γ.tied η = some (d, a) ∧
    η.1 = (k.party, me.party)
/-- What holds of the stores and the ghost, for the values T of halves that are not written and J pair keys to come. -/
structure Tied : Prop where
  once : ∀ a r k, v.link a r k ≠ none → (v.ring a).sent r k = none ∧ ∃ me tid d, .aimed a r me k tid d ∈ l
  slot : ∀ a r k h, v.link a r k = some h → v.Hidden h → ∃ η, f η = (v.ring a).made r k ∧
    ({η.1.1, η.1.2} : Finset Party) = {a.2, k.party} ∧ ∃ e ∈ γ.tied η, Alike e h.ends
  room : ∀ a b, #{n | γ.tied ((a, b), n) ≠ none} + J a b ≤ 2 * u
  claimed : ∀ h y, γ.W (cell h y) ≠ none → ∃ κ, .used h κ y true ∈ v.log
  single : ∀ a r k y d a' r' k' y' d', (v.ring a).sent r k = some y → v.dest a r k = some d → (v.ring a').sent r' k' = some y' →
    v.dest a' r' k' = some d' → y.1 = y'.1 → (a, r, k) = (a', r', k')
  partner : ∀ a r k y d me tid lo hi κ, (v.ring a).sent r k = some y → v.dest a r k = some d → .aimed a r me k tid d ∈ l →
    .used (.capsule y.1 a d) κ (.pair me k tid lo hi) true ∈ v.log → Partner T γ a d y.1 me k tid lo hi
  opened : ∀ c' d a k me tid lo hi, γ.W (cell (.capsule c' d a) (.pair k me tid lo hi)) ≠ none → ∃ c,
    .pair k me tid lo hi = half k me tid c' c k me ∧ .opened d c ∈ l ∧
    ∀ b κ, .wrapped c κ b d true ∈ v.log → b ∉ v.fallen → ∃ κ', .used (.capsule c b d) κ' (.pair me k tid lo hi) true ∈ v.log
end
variable {F : Prims E L kem.CT} {g : Val L kem} {T : Label L kem.CT → PrfIn kem.CT → Key} {f : Handle u → Key} {v : Vault L kem}
  {l : List (Mark L kem.CT)} {J J' : Party → Party → ℕ} {γ : Ghost L kem (Handle u)} {x : Door L kem} {κ : Pairs L kem} {Q : ℕ} {ρ : Room L}
  {s : Seat L} {ek : Seat L → kem.EK}
theorem hidden_back {h} (o : (turn F g x v).2.Hidden h) : v.Hidden h :=
  o.imp (mt fun m => (turn_fallen ..).2 (.inl m)) (mt fun m => (turn_fallen ..).2 (.inl m))
theorem log_up {e} (m : e ∈ v.log) : e ∈ (turn F g x v).2.log := turn_log .. ▸ List.mem_append_right _ m
theorem log_cases {e} (m : e ∈ (turn F g x v).2.log) : e ∈ news F g x v ∨ e ∈ v.log := List.mem_append.1 (turn_log .. ▸ m)
theorem Tied.still (b : Tied T f v l J γ) (j : ∀ a b, J' a b ≤ J a b) (p : ∀ s ek r me fresh k tid d, x ≠ .key s ek (.send r me fresh k tid d))
    (q : ∀ s ek r me k tid got, x = .key s ek (.link r me k tid got) → (v.ring s).sent r k = none) (c : ∀ keys, x = .pick keys → v.ring = v.start) :
    Tied T f (turn F g x v).2 (added F g x (v, l) ++ l) J' γ := by
  have st a r k := Link.still (F := F) (g := g) p q c a r k id
  refine ⟨fun a r k m => ?_, fun a r k h m o => ?_, fun a c => (Nat.add_le_add_left (j a c) _).trans (b.room a c),
    fun h y m => (b.claimed h y m).imp fun _ => log_up, fun a r k y d a' r' k' y' d' => ?_, fun a r k y d me tid lo hi κ i i' m m' => ?_,
    fun c' d a k me tid lo hi m => ?_⟩
  · rw [(st ..).2.2.2] at m; rw [(st ..).1]
    exact (b.once a r k m).imp_right fun ⟨_, _, _, z⟩ => ⟨_, _, _, List.mem_append_right _ z⟩
  · rw [(st ..).2.2.2] at m; rw [(st ..).2.1]; exact b.slot a r k h m (hidden_back o)
  · rw [(st ..).1, (st ..).1, (st ..).2.2.1, (st ..).2.2.1]; exact b.single _ _ _ _ _ _ _ _ _ _
  · rw [(st ..).1] at i; rw [(st ..).2.2.1] at i'
    refine b.partner a r k y d me tid lo hi κ i i' ((List.mem_append.1 m).resolve_left fun z => ?_) ((log_cases m').resolve_left fun z => ?_)
    · obtain ⟨_, _, z⟩ := added_aimed z; exact p _ _ _ _ _ _ _ _ z
    · obtain ⟨_, _, _, _, _, _, _, _, z, w, -⟩ := news_pair z; cases w.symm.trans (q _ _ _ _ _ _ _ z)
  · obtain ⟨c, e, o, w⟩ := b.opened _ _ _ _ _ _ _ _ m
    refine ⟨c, e, List.mem_append_right _ o, fun b' κ i n => (w b' κ ((log_cases i).resolve_left fun z => ?_)
      (mt (fun m => (turn_fallen ..).2 (.inl m)) n)).imp fun _ => log_up⟩
    obtain ⟨_, _, _, _, _, _, z, -⟩ := news_wrapped z; exact p _ _ _ _ _ _ _ _ z
theorem Tied.send {r me fresh k tid d} (b : Tied T f v l J γ) (a : Sane κ Q ρ (v, l)) (j : ∀ a b, J' a b ≤ J a b)
    (c : ¬ Spoilt 4 (added F g (.key s ek (.send r me fresh k tid d)) (v, l) ++ l)) :
    Tied T f (turn F g (.key s ek (.send r me fresh k tid d)) v).2 (added F g (.key s ek (.send r me fresh k tid d)) (v, l) ++ l) J' γ := by
  obtain ⟨st, p₁, p₂, p₃, p₄⟩ := sending (F := F) (g := g) (v := v) (s := s) (ek := ek) (r := r) (me := me) (fresh := fresh) (k := k) (tid := tid) (d := d)
  have first {me' tid' d'} : .aimed s r me' k tid' d' ∉ l := fun m => even (Spoilt.suffix c warned_suffix) (by
    have : Odd l v s (.send r me fresh k tid d) := .inr (.inr (.inr ⟨_, _, _, _, _, _, m, .inl rfl⟩))
    simp [warned, this])
  generalize hy : capsule g v s ek me fresh k tid d = y at p₁
  have new (n : d ∉ v.fallen) : (∀ k' a' b', .wrapped y.1 k' a' b' true ∉ v.log) ∧ .opened d y.1 ∉ l := by
    have no : ¬ Steady.Bad ((trace v s (coinAt s me) (.capsule me fresh k tid)).map .event ++ (warned l v (.key s ek (.send r me fresh k tid d)) ++ l))
        (.event (.wrapped y.1 y.2 s d true)) (decide (4 < 3)) := fun z => c ⟨_, _, ⟨[], by simp [added, noted, news, logged, hy, n]⟩, z⟩
    exact ⟨fun _ _ _ m => no (bad_twice (.inl ⟨_, _, _, List.mem_append_right _ (List.mem_append_right _ (a.mem.2 m))⟩)), fun m => no (bad_twice (.inr (by simp [m])))⟩
  have here {y' d'} (i : ((turn F g (.key s ek (.send r me fresh k tid d)) v).2.ring s).sent r k = some y')
      (i' : (turn F g (.key s ek (.send r me fresh k tid d)) v).2.dest s r k = some d') : y' = y ∧ d' = d ∧ d ∉ v.fallen := by
    rw [p₃] at i'; split at i' <;> cases i'
    exact ⟨Option.some.inj (i.symm.trans p₁), rfl, ‹_›⟩
  have made {a' r' k' y' d'} (i : (v.ring a').sent r' k' = some y') (i' : v.dest a' r' k' = some d') : .wrapped y'.1 y'.2 a' d' true ∈ v.log := by
    obtain ⟨_, _, _, -, ⟨w, z⟩ | ⟨w, -⟩⟩ := a.sent _ _ _ _ i <;> cases i'.symm.trans w; exact z
  have old {h κ p q t lo hi} (m : .used h κ (.pair p q t lo hi) true ∈ (turn F g (.key s ek (.send r me fresh k tid d)) v).2.log) :
      .used h κ (.pair p q t lo hi) true ∈ v.log :=
    (log_cases m).resolve_left fun z => by obtain ⟨_, _, _, _, _, _, _, _, z, -⟩ := news_pair z; cases z
  refine ⟨fun a' r' k' m => ?_, fun a' r' k' h m o => ?_, fun a c => (Nat.add_le_add_left (j a c) _).trans (b.room a c),
    fun h y m => (b.claimed h y m).imp fun _ => log_up, fun a₁ r₁ k₁ y₁ d₁ a₂ r₂ k₂ y₂ d₂ i₁ j₁ i₂ j₂ e => ?_,
    fun a' r' k' y' d' me' tid' lo hi κ' i i' m m' => ?_, fun c' d' a' k' me' tid' lo hi m => ?_⟩
  · by_cases e : (a', r', k') = (s, r, k)
    · cases e; obtain ⟨-, _, _, _, z⟩ := b.once _ _ _ (p₄ ▸ m); exact absurd z first
    rw [(st _ _ _ e).2.2.2] at m; rw [(st _ _ _ e).1]
    exact (b.once _ _ _ m).imp_right fun ⟨_, _, _, z⟩ => ⟨_, _, _, List.mem_append_right _ z⟩
  · by_cases e : (a', r', k') = (s, r, k)
    · cases e; rw [p₂]; exact b.slot _ _ _ h (p₄ ▸ m) (hidden_back o)
    rw [(st _ _ _ e).2.2.2] at m; rw [(st _ _ _ e).2.1]; exact b.slot _ _ _ h m (hidden_back o)
  · by_cases e₁ : (a₁, r₁, k₁) = (s, r, k) <;> by_cases e₂ : (a₂, r₂, k₂) = (s, r, k)
    · exact e₁.trans e₂.symm
    · cases e₁; obtain ⟨rfl, -, n⟩ := here i₁ j₁
      rw [(st _ _ _ e₂).1] at i₂; rw [(st _ _ _ e₂).2.2.1] at j₂
      exact absurd (e ▸ made i₂ j₂) ((new n).1 _ _ _)
    · cases e₂; obtain ⟨rfl, -, n⟩ := here i₂ j₂
      rw [(st _ _ _ e₁).1] at i₁; rw [(st _ _ _ e₁).2.2.1] at j₁
      exact absurd (e ▸ made i₁ j₁) ((new n).1 _ _ _)
    · rw [(st _ _ _ e₁).1] at i₁; rw [(st _ _ _ e₁).2.2.1] at j₁; rw [(st _ _ _ e₂).1] at i₂; rw [(st _ _ _ e₂).2.2.1] at j₂
      exact b.single _ _ _ _ _ _ _ _ _ _ i₁ j₁ i₂ j₂ e
  · by_cases e : (a', r', k') = (s, r, k)
    · cases e; obtain ⟨rfl, rfl, n⟩ := here i i'
      obtain ⟨t, w, z⟩ := a.of_mem (a.mem.2 (old m'))
      obtain ⟨⟨_, z⟩, -⟩ := z.sealed _ _ _ _ _ (.inl ⟨rfl, rfl, rfl⟩)
      exact absurd (a.mem.1 (w.subset (.tail _ z))) ((new n).1 _ _ _)
    rw [(st _ _ _ e).1] at i; rw [(st _ _ _ e).2.2.1] at i'
    refine b.partner _ _ _ _ _ _ _ _ _ κ' i i' ((List.mem_append.1 m).resolve_left fun z => ?_) (old m')
    obtain ⟨_, _, z⟩ := added_aimed z; cases z; exact e rfl
  · obtain ⟨c₀, e, o, w⟩ := b.opened _ _ _ _ _ _ _ _ m
    refine ⟨c₀, e, List.mem_append_right _ o, fun b' κ' i n => (w b' κ' ((log_cases i).resolve_left fun z => ?_)
      (mt (fun m => (turn_fallen ..).2 (.inl m)) n)).imp fun _ => log_up⟩
    obtain ⟨_, _, _, _, _, _, z, q, p⟩ := news_wrapped z
    cases z; exact (new (by simpa using p)).2 (hy ▸ q ▸ o)

/-! ## The forming of a pair key -/
theorem half_swap {me k a b : Number} {tid} {c c' : kem.CT} (n : me ≠ k) : half k me tid c' c a b = half me k tid c c' a b := by
  rcases lt_or_gt_of_ne n with p | p <;> simp [half, p, p.not_gt]
theorem half_inj {me k a b : Number} {tid} {c c' d d' : kem.CT} (e : half me k tid c c' a b = half me k tid d d' a b) : c = d ∧ c' = d' := by
  by_cases p : me < k <;> simp only [half, p, if_true, if_false, PrfIn.pair.injEq, true_and] at e; exacts [e, e.symm]
/-- Two machines that name each other's numbers in one request send to each other. -/
theorem facing (a : Sane κ Q ρ (v, l)) (o : .odd ∉ l) {r r' me k tid d a' b} (m : .aimed s r me k tid d ∈ l) (m' : .aimed a' r' k me tid b ∈ l) :
    a' = d := by
  obtain ⟨n, -, e | e⟩ := a.seated (List.suffix_refl _) o m m'
  · cases e; exact absurd rfl n
  · exact (e.2 rfl (k, d) (by simp) (k, a') (by simp) rfl).symm
variable {r : ℕ} {me k : Number} {tid : Digest} {got : kem.CT} {y : kem.CT × Key}
/-- A hidden pair key whose own half was not read gets a new handle. -/
theorem Tied.new {d} (b : Tied T f v l J γ) (a : Sane κ Q ρ (v, l)) (t : Fit 4 γ l) (o : .odd ∉ warned l v (.key s ek (.link r me k tid got)) ++ l)
    (j : 0 < J me.party k.party) (i : (v.ring s).sent r k = some y) (i' : v.dest s r k = some d) (n : s ∉ v.fallen) (n' : d ∉ v.fallen)
    (c : ∀ κ, .used (.capsule y.1 s d) κ (half me k tid y.1 got me k) true ∉ v.log) : ∃ z η e, New v γ (.key s ek (.link r me k tid got)) z η e := by
  obtain ⟨ne, d', m, ⟨w, w'⟩ | ⟨w, -⟩⟩ := aimed_of a o i <;> cases i'.symm.trans w
  obtain ⟨p, q⟩ : ∃ p, γ.tied ((me.party, k.party), p) = none := by
    by_contra z
    have := b.room me.party k.party
    rw [filter_true_of_mem (p := fun n => γ.tied ((me.party, k.party), n) ≠ none) fun p _ q => z ⟨p, q⟩, card_univ, Fintype.card_fin] at this
    omega
  refine ⟨_, (_, p), _, _, _, _, _, _, _, _, _, _, rfl, i, i', n, n', ne, c, not_not.1 fun z => (b.claimed _ _ z).elim c, fun h e => not_not.1 fun z => ?_,
    rfl, rfl, q, rfl⟩
  obtain ⟨_, a', rfl, -⟩ := got_spec e
  obtain ⟨⟨η, c'⟩, z'⟩ := Option.ne_none_iff_exists'.1 z
  obtain ⟨_, -, ⟨_, ⟨⟩, -⟩ | ⟨_, _, _, _, _, _, _, _, _, ⟨⟩, -, m', -⟩ | ⟨_, _, _, _, _, _, _, _, _, ⟨⟩, -⟩⟩ := t _ _ _ z'
  obtain rfl := facing a (fun z => o (List.mem_append_right _ z)) m m'
  obtain ⟨c₀, e', -, z''⟩ := b.opened _ _ _ _ _ _ _ _ z
  obtain rfl : y.1 = c₀ := (half_inj (e'.trans (half_swap ne))).1
  exact (z'' _ _ w' n).elim c
theorem cell_ne {h h' : Label L kem.CT} {p q p' q' : Number} {t t' lo lo' hi hi'} (n : p ≠ p') :
    cell h (.pair p q t lo hi) ≠ cell h' (.pair p' q' t' lo' hi') := fun e => by cases e; exact n rfl
theorem put_self (z η e c) : (put γ z η e c).W z = some (η, c) := by simp [put]
theorem xor_cancel (a b : Key) : xor (n := 32) (xor a b) b = a := by rw [Rare.xor_assoc, Rare.xor_self, Rare.xor_zero]
/-- The value of a half under the secret of a capsule. -/
def half' (T : Label L kem.CT → PrfIn kem.CT → Key) (f : Handle u → Key) (γ : Ghost L kem (Handle u)) (h : Label L kem.CT) (y : PrfIn kem.CT) : Key :=
  (γ.W (cell h y)).elim (T h y) fun w => xor (f w.1) w.2
variable {G : Ghost L kem (Handle u) → Val L kem}
  (read : ∀ γ c a b κ p q t lo hi, G γ (some (.capsule c a b), κ, .pair p q t lo hi) = half' T f γ (.capsule c a b) (.pair p q t lo hi))
  (same : ∀ γ γ' r κ p q t lo hi, (∀ h, γ'.W (cell h (.pair p q t lo hi)) = γ.W (cell h (.pair p q t lo hi))) →
    G γ' (r, κ, .pair p q t lo hi) = G γ (r, κ, .pair p q t lo hi))
include read same in
theorem Tied.link {γ'} {B : Key} (b : Tied T f v l J γ) (a : Sane κ Q ρ (v, l)) (t : Fit 4 γ l) (i : (v.ring s).sent r k = some y) (sh : me.party = s.2)
    (j : ∀ a b, J' a b ≤ J a b) (j' : J' me.party k.party < J me.party k.party)
    (hB : peek (G γ) v s (.got got) (Rare.opened .own v s r me k tid got y) (half me k tid y.1 got k me) = B)
    (e : γ' = plant (.key s ek (.link r me k tid got)) v γ B)
    (c : ¬ Spoilt 4 (added F (G γ') (.key s ek (.link r me k tid got)) (v, l) ++ l)) :
    Tied T f (turn F (G γ') (.key s ek (.link r me k tid got)) v).2 (added F (G γ') (.key s ek (.link r me k tid got)) (v, l) ++ l) J' γ' := by
  obtain ⟨st, p₁, p₂, p₃, p₄, p₅⟩ := linking (F := F) (g := G γ') (l := l) (ek := ek) (me := me) (tid := tid) (got := got) i
  have fl := (turn_key F (G γ') v s ek (.link r me k tid got)).2.2.1
  have o := even (Spoilt.suffix c warned_suffix)
  have c₀ : ¬ Spoilt 4 l := Spoilt.suffix c (List.suffix_append ..)
  obtain ⟨ne, d, m₀, dd⟩ := aimed_of a o i
  have cases : (γ' = γ ∧ ∀ z η e, ¬ New v γ (.key s ek (.link r me k tid got)) z η e) ∨ ∃ η, v.dest s r k = some d ∧ s ∉ v.fallen ∧ d ∉ v.fallen ∧
      (∀ κ, .used (.capsule y.1 s d) κ (half me k tid y.1 got me k) true ∉ v.log) ∧
      (∀ h, v.label s (.got got) = some h → γ.W (cell h (half me k tid y.1 got k me)) = none) ∧ η.1 = (me.party, k.party) ∧
      New v γ (.key s ek (.link r me k tid got)) (cell (.capsule y.1 s d) (half me k tid y.1 got me k)) η (s, d) ∧
      γ' = put γ (cell (.capsule y.1 s d) (half me k tid y.1 got me k)) η (s, d) B := by
    rw [e]
    rcases plant_cases v γ (.key s ek (.link r me k tid got)) B with q | ⟨z, η, e', n, q⟩; · exact .inl q
    refine .inr ⟨η, ?_⟩
    obtain ⟨_, _, _, _, _, _, _, _, _, w, w₁, w₂, w₃, w₄, -, w₅, -, w₆, rfl, w₇, -, rfl⟩ := id n
    cases w; cases i.symm.trans w₁
    rcases dd with ⟨w, -⟩ | ⟨w, -⟩ <;> cases w₂.symm.trans w
    exact ⟨w₂, w₃, w₄, w₅, w₆, w₇, n, q⟩
  have tied {η e'} (m : γ.tied η = some e') : γ'.tied η = some e' := e ▸ stays m
  have keeps {z w} (m : γ.W z = some w) : γ'.W z = some w := by
    rcases cases with ⟨q, -⟩ | ⟨_, -, -, -, -, -, -, n, q⟩ <;> rw [q]; exacts [m, n.keeps m]
  have off {z} (n : v.dest s r k = some d → (∀ κ, .used (.capsule y.1 s d) κ (half me k tid y.1 got me k) true ∉ v.log) →
      z ≠ cell (.capsule y.1 s d) (half me k tid y.1 got me k)) : γ'.W z = γ.W z := by
    rcases cases with ⟨q, -⟩ | ⟨_, w, -, -, w', -, -, -, q⟩ <;> rw [q]; exact update_of_ne (n w w') ..
  have hB' : peek (G γ') v s (.got got) (Rare.opened .own v s r me k tid got y) (half me k tid y.1 got k me) = B :=
    (same _ _ _ _ _ _ _ _ _ fun h => off fun _ _ => cell_ne ne.symm).trans hB
  have mine (w : v.dest s r k = some d) : v.label s (.sent r k y.1) = some (.capsule y.1 s d) := by simp [Vault.label, w]
  have theirs {a' κ'} (w : .wrapped got κ' a' s true ∈ v.log) : v.label s (.got got) = some (.capsule got a' s) := by
    obtain ⟨h, q⟩ := got_some w
    obtain ⟨_, _, rfl, w'⟩ := got_spec q
    rw [q, one_wrap c₀ (a.mem.2 w') (a.mem.2 w)]
  have pending {a' r' k' y'} (w : ((turn F (G γ') (.key s ek (.link r me k tid got)) v).2.ring a').sent r' k' = some y') :
      (a', r', k') ≠ (s, r, k) := fun q => by cases q; cases p₁.symm.trans w
  have old {a' d' c' me' k' tid' lo hi κ'} (q : Partner T γ a' d' c' me' k' tid' lo hi)
      (w : .used (.capsule c' a' d') κ' (.pair me' k' tid' lo hi) true ∈ v.log) : Partner T γ' a' d' c' me' k' tid' lo hi :=
    ⟨(off fun _ n z => n κ' (by cases z; exact w)).trans q.1, let ⟨c', η, q₁, q₂, q₃, q₄⟩ := q.2; ⟨c', η, q₁, keeps q₂, tied q₃, q₄⟩⟩
  have across (w : v.dest s r k = some d) {κ'} (m : .used (.capsule y.1 s d) κ' (half me k tid y.1 got me k) true ∈ v.log) :
      γ.W (cell (.capsule y.1 s d) (half me k tid y.1 got me k)) = none ∧ ∃ η, γ.W (cell (.capsule got d s) (half me k tid y.1 got k me)) =
        some (η, T (.capsule y.1 s d) (half me k tid y.1 got me k)) ∧ γ.tied η = some (d, s) ∧ η.1 = (k.party, me.party) := by
    obtain ⟨q, c', η, q₁, q₂⟩ := b.partner _ _ _ _ _ _ _ _ _ κ' i w m₀ m
    obtain rfl : got = c' := (half_inj (q₁.trans (half_swap ne))).2
    exact ⟨q, η, q₂⟩
  refine ⟨fun a' r' k' m => ?_, fun a' r' k' h m w => ?_, fun a' b' => ?_, fun h y' m => ?_,
    fun a₁ r₁ k₁ y₁ d₁ a₂ r₂ k₂ y₂ d₂ i₁ j₁ i₂ j₂ => ?_, fun a' r' k' y' d' me' tid' lo hi κ' w w' m m' => ?_, fun c' d' a' k' me' tid' lo hi m => ?_⟩
  · by_cases q : (a', r', k') = (s, r, k)
    · cases q; exact ⟨p₁, _, _, _, List.mem_append_right _ m₀⟩
    rw [(st _ _ _ q).2.2.2] at m; rw [(st _ _ _ q).1]
    exact (b.once _ _ _ m).imp_right fun ⟨_, _, _, z⟩ => ⟨_, _, _, List.mem_append_right _ z⟩
  · by_cases q : (a', r', k') = (s, r, k)
    swap
    · rw [(st _ _ _ q).2.2.2] at m; rw [(st _ _ _ q).2.1]
      obtain ⟨η, q₁, q₂, e', q₃, q₄⟩ := b.slot _ _ _ h m (hidden_back w)
      exact ⟨η, q₁, q₂, e', tied q₃, q₄⟩
    cases q
    rw [p₃] at m
    rcases dd with ⟨dd, -⟩ | ⟨dd, -⟩ <;> rw [dd] at m
    swap; · cases (b.once _ _ _ (by simp [show v.link s r k = some h from m])).1.symm.trans i
    have en : Alike (s, d) h.ends ∧ Alike (d, s) h.ends := by
      cases m; split; exacts [⟨.inl rfl, .inr rfl⟩, ⟨.inr rfl, .inl rfl⟩]
    have hid : v.Hidden (.capsule y.1 s d) := by
      have := hidden_back w
      cases m; split at this; exacts [this, this.symm]
    have hA : peek (G γ') v s (.sent r k y.1) y.2 (half me k tid y.1 got me k) = half' T f γ' (.capsule y.1 s d) (half me k tid y.1 got me k) := by
      rw [peek, aim_shut (mine dd) hid]; exact read ..
    rw [p₂, hA, hB']
    rcases cases with ⟨q, no⟩ | ⟨η, -, -, -, -, -, q₁, -, q⟩
    · obtain ⟨κ', m'⟩ : ∃ κ', .used (.capsule y.1 s d) κ' (half me k tid y.1 got me k) true ∈ v.log := by
        by_contra z
        obtain ⟨_, _, _, n⟩ := b.new (ek := ek) a t o (by omega) i dd hid.1 hid.2 fun κ' m => z ⟨κ', m⟩
        exact no _ _ _ n
      obtain ⟨q₁, η, q₂, q₃, q₄⟩ := across dd m'
      obtain ⟨κ'', z⟩ := b.claimed _ _ (q₂.trans_ne nofun)
      obtain ⟨_, z₁, z₂⟩ := a.of_mem (a.mem.2 z)
      obtain ⟨⟨_, z₂⟩, -⟩ := z₂.sealed _ _ _ _ _ (.inl ⟨rfl, rfl, rfl⟩)
      have hB₂ : B = half' T f γ (.capsule got d s) (half me k tid y.1 got k me) := by
        rw [← hB, peek, aim_shut (theirs (a.mem.1 (z₁.subset (.tail _ z₂)))) hid.symm]; exact read ..
      refine ⟨η, ?_, by rw [q₄, sh, pair_comm], _, tied q₃, en.2⟩
      rw [hB₂, q, half', half', q₁, q₂]
      exact ((Rare.xor_comm ..).trans (xor_cancel ..)).symm
    · refine ⟨η, ?_, by rw [q₁, sh], (s, d), by rw [q]; exact update_self .., en.1⟩
      rw [q, half', put_self]
      exact (xor_cancel ..).symm
  · rcases cases with ⟨q, -⟩ | ⟨η, -, -, -, -, -, q₁, -, q⟩ <;> rw [q]
    · exact (Nat.add_le_add_left (j ..) _).trans (b.room ..)
    by_cases z : (a', b') = (me.party, k.party)
    · cases z
      have : #{n | (put γ (cell (.capsule y.1 s d) (half me k tid y.1 got me k)) η (s, d) B).tied ((me.party, k.party), n) ≠ none} ≤
          #{n | γ.tied ((me.party, k.party), n) ≠ none} + 1 := (card_le_card fun n m => by
        by_cases z : n = η.2
        · exact mem_insert.2 (.inl z)
        · refine mem_insert_of_mem (mem_filter.2 ⟨mem_univ _, fun w => (mem_filter.1 m).2 ((update_of_ne (fun w => z ?_) ..).trans w)⟩)
          rw [← w]).trans (card_insert_le η.2 _)
      have := b.room me.party k.party
      omega
    · have (n : Fin (2 * u)) : (put γ (cell (.capsule y.1 s d) (half me k tid y.1 got me k)) η (s, d) B).tied ((a', b'), n) = γ.tied ((a', b'), n) :=
        update_of_ne (fun w => z (by rw [← q₁, ← w])) ..
      simp only [this]
      exact (Nat.add_le_add_left (j ..) _).trans (b.room ..)
  · by_cases z : γ.W (cell h y') = none
    swap; · exact (b.claimed h y' z).imp fun _ => log_up
    rcases cases with ⟨q, -⟩ | ⟨η, w, w₁, w₂, -, -, -, -, q⟩ <;> rw [q] at m; · exact absurd z m
    obtain ⟨rfl, rfl⟩ : h = .capsule y.1 s d ∧ y' = half me k tid y.1 got me k := by
      by_contra n
      exact m ((update_of_ne (fun w => n (by cases w; exact ⟨rfl, rfl⟩)) ..).trans z)
    exact ⟨y.2, by rw [p₅, marks_shut (mine w) ⟨w₁, w₂⟩ id]; simp⟩
  · rw [(st _ _ _ (pending i₁)).2.2.1] at j₁; rw [(st _ _ _ (pending i₂)).2.2.1] at j₂
    exact b.single _ _ _ _ _ _ _ _ _ _ ((st _ _ _ (pending i₁)).1 ▸ i₁) j₁ ((st _ _ _ (pending i₂)).1 ▸ i₂) j₂
  · have q := pending w
    rw [(st _ _ _ q).1] at w; rw [(st _ _ _ q).2.2.1] at w'
    replace m := (List.mem_append.1 m).resolve_left fun z => by obtain ⟨_, _, z⟩ := added_aimed z; cases z
    by_cases z : ∃ κ', .used (.capsule y'.1 a' d') κ' (.pair me' k' tid' lo hi) true ∈ v.log
    · exact z.elim fun κ' z => old (b.partner _ _ _ _ _ _ _ _ _ κ' w w' m z) z
    obtain ⟨_, _, _, _, _, _, _, _, z₁, z₂, hid, z₃⟩ := news_pair ((log_cases m').resolve_right fun m => z ⟨_, m⟩)
    cases z₁; cases i.symm.trans z₂
    rcases z₃ with ⟨z₃, -⟩ | ⟨z₃, z₄⟩
    · obtain ⟨_, z₃, z₄⟩ := Option.map_eq_some_iff.1 z₃
      exact absurd (b.single _ _ _ _ _ _ _ _ _ _ w w' i z₃ (Label.capsule.inj z₄).1.symm) q
    obtain ⟨_, _, z₅, -⟩ := got_spec z₃
    obtain ⟨z₆, rfl, rfl⟩ := Label.capsule.inj z₅
    cases z₄
    obtain rfl := facing a (fun z => o (List.mem_append_right _ z)) m₀ m
    have dd := (dd.resolve_right fun w => hid.1 w.2).1
    rw [z₆] at z z₃ hid ⊢
    rcases cases with ⟨-, no⟩ | ⟨η, -, -, -, -, q₀, q₁, -, q⟩
    · obtain ⟨_, _, _, n⟩ := b.new (ek := ek) a t o (by omega) i dd hid.2 hid.1 fun κ' m => z <|
        let ⟨_, _, w, _⟩ := across dd m; b.claimed _ _ (w.trans_ne nofun)
      exact absurd n (no _ _ _)
    refine ⟨(off fun _ _ => cell_ne ne.symm).trans (q₀ _ z₃), y.1, η, rfl, ?_, by rw [q]; exact update_self .., q₁⟩
    have : B = half' T f γ (.capsule got a' d') (half me k tid y.1 got k me) := by rw [← hB, peek, aim_shut z₃ hid]; exact read ..
    rw [half', q₀ _ z₃] at this
    rw [q]; exact (put_self ..).trans (this ▸ rfl)
  · by_cases z : γ.W (cell (.capsule c' d' a') (.pair k' me' tid' lo hi)) = none
    swap
    · obtain ⟨c₁, z₁, z₂, z₃⟩ := b.opened _ _ _ _ _ _ _ _ z
      refine ⟨c₁, z₁, List.mem_append_right _ z₂, fun b' κ' w n => (z₃ b' κ' ((log_cases w).resolve_left fun w => ?_) (fl ▸ n)).imp fun _ => log_up⟩
      obtain ⟨_, _, _, _, _, _, w, -⟩ := news_wrapped w; cases w
    rcases cases with ⟨q, -⟩ | ⟨η, -, w₁, -, -, -, -, -, q⟩ <;> rw [q] at m; · exact absurd z m
    have : cell (.capsule c' d' a') (.pair k' me' tid' lo hi) = cell (.capsule y.1 s d) (half me k tid y.1 got me k) :=
      not_not.1 fun n => m ((update_of_ne n ..).trans z)
    cases this
    refine ⟨got, rfl, List.mem_append_left _ p₄, fun b' κ' w n => ?_⟩
    replace w := (log_cases w).resolve_left fun w => by obtain ⟨_, _, _, _, _, _, w, -⟩ := news_wrapped w; cases w
    exact ⟨_, by rw [p₅, marks_shut (theirs w) ⟨fl ▸ n, w₁⟩ id]; exact .head _⟩
end Graupel.Reshare.Moves.Named.Link
