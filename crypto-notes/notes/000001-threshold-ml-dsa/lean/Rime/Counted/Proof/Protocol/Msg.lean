import Rime.Counted.Proof.Protocol.Rec
open Cost
noncomputable section
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.checkSynthOrder false
namespace Rime.Counted.Protocol
open Classical Finset Common Cost.Val
open Rime
open Common (Bytes Mat Vec Fq Out Pair Prog)
open Cost.Data (code)
open Cost.Met (bytes_size list_size fun_size fq_size mat_size vec_size)
open scoped ENNReal
variable {α β : Type} {x : Caps} {E : Library} {φ : Fees} {v : Val} {c c' : Code} {a a' b b' e e' k m m' n s N : ℕ}

theorem parties_size [Data α] (g : x.ρ ∈ Rime.rows) {f : Party x.G → α} (h : ∀ j, (code (f j)).size ≤ b) : (code f).size ≤ 5 * (b + 1) + 1 :=
  (fun_size f h).trans (by have : x.ρ.n ≤ 5 := (rows_of g).2.2.1; gcongr)
theorem inst_size (g : x.ρ ∈ Rime.rows) : ∀ {y : Run x.G}, InstOk y → (code y).size ≤ 2 ^ 21
  | .one t u z, h => by
    have := one_size h; change (code (1, t, u, z)).size ≤ _; simp only [pair_size, dig_size]; change 2 + _ + 1 ≤ _; omega
  | .two t u V f z, h => by
    have := parties_size g fun j => one_size (h.1 j); have := mark_size h.2; have := (fits z.1).2
    change (code (2, t, u, V, f, z.1, z.2)).size ≤ _; simp only [pair_size, dig_size]; change 3 + _ + 1 ≤ _; omega
  | .three t u V V' f rho sid q z, h => by
    have := parties_size g fun j => one_size (h.1 j); have := third_size h.2 h.2.2.2.2; have := parties_size g fun j => (dig_size (q j)).le
    change (code (3, t, u, V, V', f, rho, sid, q, z)).size ≤ _; simp only [pair_size, dig_size, key_size]; change 3 + _ + 1 ≤ _; omega
  | .four t u V V' rho sid f q got z, h => by
    have := parties_size g fun j => third_size (h j).1 (h j).1.2.2.2; have := parties_size g fun j => (dig_size (q j)).le
    have := parties_size g fun j => short_size (E := bareEnv) (h j).2; have := (fits z).2
    change (code (4, t, u, V, V', rho, sid, f, q, got, z)).size ≤ _; simp only [pair_size, dig_size, key_size]; change 4 + _ + 1 ≤ _; omega
instance (priority := 460) sizedInst [L : Lends E x φ] {y : Run x.G} [h : Ev E v y inst c m] : Ev E v y (sized (2 ^ 21)) c m :=
  h.as fun _ g => ⟨g.1, g.1 ▸ inst_size L.row g.2⟩
abbrev regroup : Code := .pair (.comp .fst .fst) (.pair (.comp .snd .fst) .snd)
theorem ev_regroup {γ} [Data α] [Data β] [Data γ] {y : α} {z : β} {t : γ} (h : Ev E v (y, z) (sized a) c m) (h' : Ev E v t (sized b) c' m') :
    Ev E v (y, z, t) (sized (a + b + 1)) (.comp regroup (.pair c c')) (m + m' + 12) :=
  ((h.two h').comp (m' := 9) fun _ ⟨_, _, e, g, g'⟩ => ⟨_, 9, by rw [e, g.1, g'.1]; rfl, ⟨rfl, by
    have := g.1 ▸ g.2; have := g'.1 ▸ g'.2; simp only [pair_size] at *; omega⟩, le_rfl⟩).le (by omega)

def RecOk (r : RecoveryData x.G) : Prop := PubOk r.publicValues ∧ ∀ j, (r.certifications j).1.1.length ≤ 352
instance evListed' {j : Party x.G} {l : List Dig} {o : Option (B 2592)} [h : Ev E v (l.length = (above j).length ∧ o = none) (sized a) c m] :
    Ev E v (Rime.Listed j l o) (sized 2) c m := h.test (by simp [Rime.Listed])
theorem listed_ok (g : x.ρ ∈ Rime.rows) {j : Party x.G} {l o} (h : Rime.Listed j l o) : l.length ≤ 4 ∧ o = none :=
  ⟨h.1.trans_le (above_le g j), by simpa using h.2⟩
theorem images_iff {y : Option (Dig × List Wide)} {j : Party x.G} :
    (if dealtBy j = [] then y = none else ∃ z ∈ y, z.2.length = (dealtBy j).length) ↔
      y.map (·.2.length) = if dealtBy j = [] then none else some (dealtBy j).length := by
  split_ifs <;> cases y <;> simp
instance evIteProp {P P₁ P₂ : Prop} {d : PLift (Decidable P)} [h : Ev E v (P ∧ P₁ ∨ ¬ P ∧ P₂) (sized a) c m] :
    Ev E v (@ite Prop P d.down P₁ P₂) (sized 2) c m := h.test (by split_ifs with g <;> simp [g])
instance (priority := 1100) evImages {y : Option (Dig × List Wide)} {j : Party x.G} {d : PLift (Decidable (dealtBy j = []))}
    [h : Ev E v (if dealtBy j = [] then y = none else ∃ z ∈ y, z.2.length = (dealtBy j).length) (sized a) c m] :
    Ev E v (y.map (·.2.length) = @ite _ (dealtBy j = []) d.down none (some (dealtBy j).length)) (sized 2) c m := h.test (by convert images_iff)
theorem images_ok (g : x.ρ ∈ Rime.rows) {y : Option (Dig × List Wide)} {j : Party x.G}
    (h : y.map (·.2.length) = if dealtBy j = [] then none else some (dealtBy j).length) : ∀ z ∈ y, z.2.length ≤ 6 := by
  rintro z rfl
  have := (led_hold g j).trans hold_le
  split_ifs at h <;> simp at h; omega

section
variable [L : Lends E x φ] {t u V V' sid : Dig} {rho : Key} {c₁ c₂ c₃ : Code} {m₁ m₂ m₃ : ℕ}
omit L in
theorem keep [Data α] {y : α} {r : _root_.Cost.Rep α} {P : α → Prop} (h : Ev E v y r c m) (e : ∀ w, r y w → w = code y) (g : P y) : Ev E v y (coded P) c m :=
  h.as fun w u => ⟨e w u, g⟩
omit L in
theorem each_of {f : Fin n → α} {r : _root_.Cost.Rep α} (h : Ev E v f (listed r) c m) (j) : ∃ w, r (f j) w := let ⟨_, g⟩ := held_of h; listed_all g j
instance (priority := 450) sizedOnes {f : Party x.G → FirstEntry} [h : Ev E v f (listed one) c m] : Ev E v f (sized 14181) c m :=
  h.as fun _ g => ⟨listed_exact g, listed_exact g ▸ parties_size L.row fun j => let ⟨_, u⟩ := listed_all g j; one_size u.2⟩
instance (priority := 450) sizedThirds {f : Party x.G → ThirdEntry x.G} [h : Ev E v f (listed third) c m] : Ev E v f (sized 1945906) c m :=
  h.as fun _ g => ⟨listed_exact g, listed_exact g ▸ parties_size L.row fun j => let ⟨_, u⟩ := listed_all g j; third_size u.2 u.2.2.2.2⟩
abbrev payloads : _root_.Cost.Rep (List Key) := coded (·.length ≤ 15)
instance (priority := 450) sizedGot {f : Party x.G → List Key} [h : Ev E v f (listed (many (sized a) k)) c m] [u : Le k 15] :
    Ev E v f (sized 19436) c m := h.as fun _ ⟨g, e, t⟩ => by
  obtain rfl : g = fun j => code (f j) := funext fun j => (code_of_many (t j)).1
  exact ⟨e.trans (code_listed f).symm, e ▸ code_listed f ▸ parties_size L.row fun j => short_size (E := E) ((t j).1.trans u.out)⟩
instance instOne {y : FirstEntry} [h : Field E v (t, u, y) s c m] [h' : Ev E v y one c' m'] :
    Ev E v (Run.one t u y : Run x.G) inst (.pair (.num 1) c) (m + 7) :=
  keep (tagged 1 h rfl) (fun _ => And.left) (let ⟨_, g⟩ := held_of h'; g.2)
instance instTwo {f} {y : SecondEntry x.G} {z} [h : Field E v (t, u, V, f, y, z) s c m] [h₁ : Ev E v f (listed one) c₁ m₁] [h₂ : Ev E v z mark c₂ m₂] :
    Ev E v (Run.two t u V f (y, z)) inst (.pair (.num 2) c) (m + 7) :=
  keep (tagged 2 h rfl) (fun _ => And.left) ⟨fun j => let ⟨_, g⟩ := each_of h₁ j; g.2, let ⟨_, g⟩ := held_of h₂; g.2⟩
instance instThree {f q} {y : ThirdEntry x.G} [h : Field E v (t, u, V, V', f, rho, sid, q, y) s c m] [h₁ : Ev E v f (listed one) c₁ m₁]
    [h₂ : Ev E v y third c₂ m₂] : Ev E v (Run.three t u V V' f rho sid q y) inst (.pair (.num 3) c) (m + 7) :=
  keep (tagged 3 h rfl) (fun _ => And.left) ⟨fun j => let ⟨_, g⟩ := each_of h₁ j; g.2, let ⟨_, g⟩ := held_of h₂; g.2⟩
instance instFour {f : Party x.G → ThirdEntry x.G} {q got o} [h : Field E v (t, u, V, V', rho, sid, f, q, got, o) s c m] [h₁ : Ev E v f (listed third) c₁ m₁]
    [h₂ : Ev E v got (listed (many (sized a) k)) c₂ m₂] [l : Le k 15] : Ev E v (Run.four t u V V' rho sid f q got o) inst (.pair (.num 4) c) (m + 7) :=
  keep (tagged 4 h rfl) (fun _ => And.left) fun j => ⟨let ⟨_, g⟩ := each_of h₁ j; g.2, let ⟨_, g⟩ := each_of h₂ j; g.1.trans l.out⟩
omit L in
theorem sendable [Data α] {y : α} {z : Message x.G} (t : ℕ) (h : Field E v y s c m) (e : code z = code (t, y)) (l : Lin φ s a b) (u : Le a 0)
    (u' : Le b 2097145) (g : match z with | .two (_, s) | .certification _ _ (_, s) => MarkOk s | _ => True) (ht : t < 32 := by decide) :
    Ev E v z message (.pair (.num t) c) (m + 7) := (tagged t h e ht).as fun _ w => ⟨sized_le (by
  have := l.out; have := u'.out; rw [Nat.le_zero.1 u.out] at *; omega) w, by cases z <;> exact g⟩
instance msgOne [Lends E x φ] {y : FirstEntry} [h : Field E v y s c m] [l : Lin φ s a b] [l₁ : Le a 0]
    [l₂ : Le b 2097145] : Ev E v (Message.one y : Message x.G) message (.pair (.num 1) c) (m + 7) :=
  sendable 1 h rfl l l₁ l₂ trivial
instance msgTwo [Lends E x φ] {y : SecondEntry x.G} {z} [h : Field E v (y, z) s c m] [l : Lin φ s a b] [l₁ : Le a 0]
    [l₂ : Le b 2097145] [h' : Ev E v z mark c' m'] :
    Ev E v (Message.two (y, z)) message (.pair (.num 2) c) (m + 7) := sendable 2 h rfl l l₁ l₂ (let ⟨_, g⟩ := held_of h'; g.2)
instance msgThree [Lends E x φ] {y : ThirdEntry x.G} {ps : List (B 1568 × List Key)} {ts} [h : Field E v (y, ps, ts) s c m] [l : Lin φ s a b] [l₁ : Le a 0]
    [l₂ : Le b 2097145] :
    Ev E v (Message.three y ps ts) message (.pair (.num 3) c) (m + 7) := sendable 3 h rfl l l₁ l₂ trivial
instance msgFour [Lends E x φ] {o} [h : Field E v o s c m] [l : Lin φ s a b] [l₁ : Le a 0]
    [l₂ : Le b 2097145] : Ev E v (Message.four o : Message x.G) message (.pair (.num 4) c) (m + 7) :=
  sendable 4 h rfl l l₁ l₂ trivial
instance msgCertified [Lends E x φ] {P : Public x.G} {y : Box} {z} [h : Field E v (V, P, y, z) s c m] [l : Lin φ s a b] [l₁ : Le a 0]
    [l₂ : Le b 2097145] [h' : Ev E v z mark c' m'] :
    Ev E v (Message.certification V P (y, z)) message (.pair (.num 5) c) (m + 7) := sendable 5 h rfl l l₁ l₂ (let ⟨_, g⟩ := held_of h'; g.2)
instance msgEnded [Lends E x φ] {ks : List Key} {o : Seed} {ds : List Dig} [h : Field E v (ks, o, ds) s c m] [l : Lin φ s a b] [l₁ : Le a 0]
    [l₂ : Le b 2097145] :
    Ev E v (Message.failed ks o ds : Message x.G) message (.pair (.num 6) c) (m + 7) := sendable 6 h rfl l l₁ l₂ trivial
end
end Rime.Counted.Protocol
