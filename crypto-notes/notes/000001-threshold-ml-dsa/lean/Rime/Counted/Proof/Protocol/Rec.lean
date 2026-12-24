import Rime.Counted.Proof.Protocol.Party
import Rime.Proof.KeyGeneration.ShellInvEval
import Rime.Proof.KeyGeneration.ShellRunGo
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

scoped instance (priority := 940) varRight {y : α} {r} {u w : Val} [h : Var (pair u w) y r c n] :
    Var (pair v (pair u w)) y r (.comp c .snd) (n + 2) :=
  ⟨fun E => (Ev.comp (e := ()) (r := fun _ t => t = pair u w) ⟨_, 1, rfl, rfl, le_rfl⟩ fun _ e => e ▸ h.out E).le (by omega)⟩
theorem pair_size [Data α] [Data β] (y : α) (z : β) : (code (y, z)).size = (code y).size + (code z).size + 1 := rfl
theorem dig_size (d : Dig) : (code d).size = 514 := (_root_.Cost.bytes_size (List.ofFn d)).trans (by simp)
theorem key_size (d : Key) : (code d).size = 258 := (_root_.Cost.bytes_size (List.ofFn d)).trans (by simp)
def bareEnv : Library := ⟨fun _ _ => pure (num 0), fun _ _ => pure (num 0), fun _ _ => 0, fun _ => 0⟩

instance (priority := 460) evCells [Data α] [u : Snug E α b] {l : List α} [h : Ev E v l (sized a) c m] : Ev E v l (many (sized b) a) c m :=
  h.as fun _ g => by obtain ⟨rfl, g⟩ := g; exact many_snug (E := E) ((many_of_code l g).2.le.trans g)
instance (priority := 600) fieldList [Data α] {l : List α} [h : Ev E v l (many (sized b) k) c m] : Field E v l (k * (b + 1) + 1) c m := ⟨h.coded⟩
instance (priority := 650) fieldCells [Data α] [u : Snug E α b] {l : List α} [h : Ev E v l (many (sized a) k) c m] :
    Field E v l (k * (b + 1) + 1) c m := ⟨h.as fun _ g => (code_of_many g).1 ▸ ⟨rfl, short_size (E := E) g.1⟩⟩
instance (priority := 1100) evPad [L : Lends E x φ] {i : Party x.G} {f : Fin (dealtBy i).length → Wide} [h : Ev E v f (sized a) c m] :
    Ev E v (List.ofFn f) (many (sized 38401) (hold x)) c m :=
  h.as fun _ g => g.1 ▸ many_snug (E := E) (by simpa using led_hold L.row i)
instance (priority := 1100) evAllPad {i : Party x.G} {f : Fin (dealtBy i).length → Wide}
    [h : Ev E v (∀ y ∈ List.ofFn f, ¬ y = 0) (sized a) c m] : Ev E v (∀ k, f k ≠ 0) (sized 2) c m := h.test (by simp)
theorem listed_exact [Data α] {r : _root_.Cost.Rep α} [s : _root_.Cost.Sub r exact] {f : Fin n → α} {w} (h : listed r f w) : w = code f := by
  obtain ⟨g, rfl, h⟩ := h; rw [code_listed, show g = fun i => code (f i) from funext fun i => s.out _ _ (h i)]
theorem listed_all {r : _root_.Cost.Rep α} {f : Fin n → α} {w} (h : listed r f w) (i) : ∃ u, r (f i) u := let ⟨g, _, h⟩ := h; ⟨g i, h i⟩
instance (priority := 290) evListed [L : Lends E x φ] {f : Fin x.ρ.n → α} {r} {t : _root_.Cost.Held (sized (wd 5) : _root_.Cost.Rep (Fin x.ρ.n)) → _root_.Cost.Rep α}
    [h : ∀ i : _root_.Cost.Held (sized (wd 5) : _root_.Cost.Rep (Fin x.ρ.n)), Ev E (pair v i.w) (f i.a) (t i) c m] [e : Const t r] :
    Ev E v (fun j => asIs (f j)) (listed r) (.comp (upToBy .snd (.num 0) storeRound) (.pair (upToBy (cst 3 x.ρ.n) (.num 0)
      (ap .put .snd (.pair (.comp .snd .fst) (.comp c .fst)))) (cst 3 x.ρ.n))) (5 * m + 571) :=
  (evTable (f := f) (N := 5)).unload.le (by simp only [widths]; omega)
instance (priority := 280) evPartiesCode [Data α] [L : Lends E x φ] {f : Fin x.ρ.n → α} [h : Ev E v f (listed (sized b)) c m] :
    Ev E v f (sized (5 * (b + 1) + 1)) c m := h.as fun _ g => by
  obtain rfl := listed_exact g
  exact ⟨rfl, (fun_size f fun j => let ⟨_, u⟩ := listed_all g j; u.1 ▸ u.2).trans (by have := (rows_of L.row).2.2.1; gcongr)⟩

abbrev one : _root_.Cost.Rep FirstEntry := coded OneOk
abbrev third : _root_.Cost.Rep (ThirdEntry x.G) := coded ThirdOk
abbrev mark : _root_.Cost.Rep (Shake.Mark Bytes) := coded MarkOk
def PubOk (P : Public x.G) : Prop := ∀ j, (P.ids j).2.1.length ≤ 4 ∧ (P.ids j).2.2 = none
abbrev public' : _root_.Cost.Rep (Public x.G) := coded PubOk
theorem one_size {y : FirstEntry} (h : OneOk y) : (code y).size ≤ 2835 := by
  have := short_size (E := bareEnv) h; change (code (y.nonce, y.coin, y.deals)).size ≤ _; simp only [pair_size, dig_size, key_size]; omega
theorem img_size {y : Option (Dig × List Wide)} (h : ∀ z ∈ y, z.2.length ≤ k) : (code y).size ≤ k * 38402 + 519 := by
  cases y with
  | none => change 1 ≤ _; omega
  | some z => have := short_size (E := bareEnv) (h z rfl); change 2 + (code (z.1, z.2)).size + 1 ≤ _; simp only [pair_size, dig_size]; omega
theorem third_size {y : ThirdEntry x.G} (h : ThirdOk y) (g : ∀ z ∈ y.images, z.2.length ≤ k) : (code y).size ≤ k * 38402 + 5160 := by
  have := short_size (E := bareEnv) h.1; have := short_size (E := bareEnv) h.2.1; have := img_size g
  have e : (code y.sessionKey).size = 1 := by rw [h.2.2.1]; rfl
  change (code (y.tags, y.rootId, y.pairIds, y.sessionKey, y.images)).size ≤ _; simp only [pair_size, dig_size]; omega
theorem mark_size {y : Shake.Mark Bytes} (h : MarkOk y) : (code y).size ≤ 1290 := by
  obtain ⟨⟨⟨t, u⟩, r⟩, o⟩ := y; obtain ⟨h, rfl⟩ := h
  have e : (code (none : Option Bytes)).size = 1 := rfl
  simp only [pair_size, key_size, _root_.Cost.bytes_size, e] at *; omega
theorem ids_size {y : Dig × List Dig × Option (B 2592)} (h : y.2.1.length ≤ 4 ∧ y.2.2 = none) : (code y).size ≤ 2578 := by
  obtain ⟨t, u, o⟩ := y; obtain ⟨h, rfl⟩ := h
  have := short_size (E := bareEnv) h; have e : (code (none : Option (B 2592))).size = 1 := rfl
  simp only [pair_size, dig_size, e] at *; omega
theorem imgs_size (g : x.ρ ∈ Rime.rows) (f : PieceSet x.G → Vec 6 Fq) : (code f).size ≤ 384021 :=
  short_size (E := bareEnv) (k := 10) (l := (pieceSets x.G).map f) (by simpa using parts_le g)
theorem pub_size (g : x.ρ ∈ Rime.rows) {P : Public x.G} (h : PubOk P) : (code P).size ≤ 397692 := by
  have := imgs_size g P.img; have := (rows_of g).2.2.1
  have : (code P.ids).size ≤ x.ρ.n * (2578 + 1) + 1 := fun_size P.ids fun j => ids_size (h j)
  change (code (P.rho, P.sid, P.ids, P.img)).size ≤ _; simp only [pair_size, dig_size, key_size]; omega
instance (priority := 460) sizedOne {y : FirstEntry} [h : Ev E v y one c m] : Ev E v y (sized 2835) c m := h.as fun _ g => ⟨g.1, g.1 ▸ one_size g.2⟩
instance (priority := 460) sizedThird {y : ThirdEntry x.G} [h : Ev E v y third c m] : Ev E v y (sized 389180) c m :=
  h.as fun _ g => ⟨g.1, g.1 ▸ third_size g.2 g.2.2.2.2⟩
instance (priority := 460) sizedMark {y : Shake.Mark Bytes} [h : Ev E v y mark c m] : Ev E v y (sized 1290) c m :=
  h.as fun _ g => ⟨g.1, g.1 ▸ mark_size g.2⟩
instance (priority := 460) sizedPub [L : Lends E x φ] {P : Public x.G} [h : Ev E v P public' c m] : Ev E v P (sized 397692) c m :=
  h.as fun _ g => ⟨g.1, g.1 ▸ pub_size L.row g.2⟩
theorem held_of {y : α} {r : _root_.Cost.Rep α} (h : Ev E v y r c m) : ∃ w, r y w := let ⟨w, _, _, g, _⟩ := h.out; ⟨w, g⟩
instance {y : FirstEntry} [h : Ev E v y one c m] : Scant x E v (.entry (.one y)) := ⟨let ⟨_, g⟩ := held_of h; g.2.trans (by decide)⟩
instance {y : ThirdEntry x.G} [h : Ev E v y third c m] : Scant x E v (.entry (.three y)) :=
  ⟨let ⟨_, g⟩ := held_of h; ⟨g.2.1.trans (by decide), g.2.2.1.trans (by decide), g.2.2.2.2⟩⟩
instance {P : Public x.G} [h : Ev E v P public' c m] : Scant x E v (.publicValues P) := ⟨let ⟨_, g⟩ := held_of h; fun j => (g.2 j).1.trans (by decide)⟩

abbrev digs : _root_.Cost.Rep (List Dig) := many (sized 514) 4
abbrev absent [Data α] : _root_.Cost.Rep (Option α) := coded (· = none)
instance (priority := 850) evAbsent [Data α] : Ev E v (none : Option α) absent (.num 0) 1 := ⟨_, _, rfl, ⟨rfl, rfl⟩, le_rfl⟩
abbrev images (k : ℕ) : _root_.Cost.Rep (Option (Dig × List Wide)) := maybe (both (sized 514) (many (sized 38401) k))
abbrev idsOf : _root_.Cost.Rep (Dig × List Dig × Option (B 2592)) := coded fun y => y.2.1.length ≤ 4 ∧ y.2.2 = none
theorem images_code : ∀ {y : Option (Dig × List Wide)}, (∀ z ∈ y, z.2.length ≤ k) → images k y (code y)
  | none, _ => rfl | some z, h => ⟨rfl, fits _, many_snug (E := bareEnv) (h z rfl)⟩
instance {y : FirstEntry} [h : Ev E v y (sized b) c m] : Ev E v y.nonce (sized 258) (.comp .fst c) (m + 1 + 1) :=
  h.comp fun _ g => ⟨_, _, rfl, by obtain rfl := g.1; exact fits y.nonce, le_rfl⟩
instance {y : FirstEntry} [h : Ev E v y (sized b) c m] : Ev E v y.coin (sized 514) (.comp (.comp .fst .snd) c) (m + 3 + 1) :=
  h.comp fun _ g => ⟨_, _, rfl, by obtain rfl := g.1; exact fits y.coin, le_rfl⟩
instance (priority := 900) {y : FirstEntry} [h : Ev E v y (sized b) c m] : Ev E v y.deals (sized b) (.comp (.comp .snd .snd) c) (m + 3 + 1) :=
  h.comp fun _ g => ⟨_, _, rfl, by obtain rfl := g.1; exact ⟨rfl, (le_pair (le_pair g.2).2).2⟩, le_rfl⟩
instance {y : FirstEntry} [h : Ev E v y one c m] : Ev E v y.deals digs (.comp (.comp .snd .snd) c) (m + 3 + 1) :=
  h.comp fun _ g => ⟨_, _, rfl, by obtain rfl := g.1; exact many_snug (E := E) g.2, le_rfl⟩
instance {y : SecondEntry x.G} [h : Ev E v y (sized b) c m] : Ev E v y.ek (sized 12546) (.comp .fst c) (m + 1 + 1) :=
  h.comp fun _ g => ⟨_, _, rfl, by obtain rfl := g.1; exact fits y.ek, le_rfl⟩
instance {y : SecondEntry x.G} [h : Ev E v y (sized b) c m] : Ev E v y.coin (sized 258) (.comp .snd c) (m + 1 + 1) :=
  h.comp fun _ g => ⟨_, _, rfl, by obtain rfl := g.1; exact fits y.coin, le_rfl⟩
instance (priority := 900) {y : ThirdEntry x.G} [h : Ev E v y (sized b) c m] : Ev E v y.tags (sized b) (.comp .fst c) (m + 1 + 1) :=
  h.comp fun _ g => ⟨_, _, rfl, by obtain rfl := g.1; exact ⟨rfl, (le_pair g.2).1⟩, le_rfl⟩
instance {y : ThirdEntry x.G} [h : Ev E v y (sized b) c m] : Ev E v y.rootId (sized 514) (.comp (.comp .fst .snd) c) (m + 3 + 1) :=
  h.comp fun _ g => ⟨_, _, rfl, by obtain rfl := g.1; exact fits y.rootId, le_rfl⟩
instance (priority := 900) {y : ThirdEntry x.G} [h : Ev E v y (sized b) c m] : Ev E v y.pairIds (sized b) (.comp (.comp .fst (.comp .snd .snd)) c) (m + 5 + 1) :=
  h.comp fun _ g => ⟨_, _, rfl, by obtain rfl := g.1; exact ⟨rfl, (le_pair (le_pair (le_pair g.2).2).2).1⟩, le_rfl⟩
instance (priority := 900) {y : ThirdEntry x.G} [h : Ev E v y (sized b) c m] : Ev E v y.sessionKey (sized b) (.comp (.comp .fst (.comp .snd (.comp .snd .snd))) c) (m + 7 + 1) :=
  h.comp fun _ g => ⟨_, _, rfl, by obtain rfl := g.1; exact ⟨rfl, (le_pair (le_pair (le_pair (le_pair g.2).2).2).2).1⟩, le_rfl⟩
instance (priority := 900) {y : ThirdEntry x.G} [h : Ev E v y (sized b) c m] : Ev E v y.images (sized b) (.comp (.comp .snd (.comp .snd (.comp .snd .snd))) c) (m + 7 + 1) :=
  h.comp fun _ g => ⟨_, _, rfl, by obtain rfl := g.1; exact ⟨rfl, (le_pair (le_pair (le_pair (le_pair g.2).2).2).2).2⟩, le_rfl⟩
instance {y : ThirdEntry x.G} [h : Ev E v y third c m] : Ev E v y.images (images 10) (.comp (.comp .snd (.comp .snd (.comp .snd .snd))) c) (m + 7 + 1) :=
  h.comp fun _ g => ⟨_, _, rfl, by obtain rfl := g.1; exact images_code g.2.2.2.2, le_rfl⟩
instance {y : Public x.G} [h : Ev E v y (sized b) c m] : Ev E v y.rho (sized 258) (.comp .fst c) (m + 1 + 1) :=
  h.comp fun _ g => ⟨_, _, rfl, by obtain rfl := g.1; exact fits y.rho, le_rfl⟩
instance {y : Public x.G} [h : Ev E v y (sized b) c m] : Ev E v y.sid (sized 514) (.comp (.comp .fst .snd) c) (m + 3 + 1) :=
  h.comp fun _ g => ⟨_, _, rfl, by obtain rfl := g.1; exact fits y.sid, le_rfl⟩
instance (priority := 900) {y : Public x.G} [h : Ev E v y (sized b) c m] : Ev E v y.ids (sized b) (.comp (.comp .fst (.comp .snd .snd)) c) (m + 5 + 1) :=
  h.comp fun _ g => ⟨_, _, rfl, by obtain rfl := g.1; exact ⟨rfl, (le_pair (le_pair (le_pair g.2).2).2).1⟩, le_rfl⟩
instance {y : Public x.G} [h : Ev E v y public' c m] : Ev E v y.ids (listed idsOf) (.comp (.comp .fst (.comp .snd .snd)) c) (m + 5 + 1) :=
  h.comp fun _ g => ⟨_, _, rfl, by obtain rfl := g.1; exact listed_code fun j => ⟨rfl, g.2 j⟩, le_rfl⟩
instance [Lends E x φ] {y : Public x.G} [h : Ev E v y public' c m] : Ev E v y.img (bySets six) (.comp (.comp .snd (.comp .snd .snd)) c) (m + 5 + 1) :=
  h.comp fun _ g => ⟨_, _, rfl, by obtain rfl := g.1; exact bySets_of_code fun _ => fits _, le_rfl⟩
instance {y : RecoveryData x.G} [h : Ev E v y (sized b) c m] : Ev E v y.view (sized 514) (.comp .fst c) (m + 1 + 1) :=
  h.comp fun _ g => ⟨_, _, rfl, by obtain rfl := g.1; exact fits y.view, le_rfl⟩
instance (priority := 900) {y : RecoveryData x.G} [h : Ev E v y (sized b) c m] : Ev E v y.publicValues (sized b) (.comp (.comp .fst .snd) c) (m + 3 + 1) :=
  h.comp fun _ g => ⟨_, _, rfl, by obtain rfl := g.1; exact ⟨rfl, (le_pair (le_pair g.2).2).1⟩, le_rfl⟩
instance (priority := 900) {y : RecoveryData x.G} [h : Ev E v y (sized b) c m] : Ev E v y.certifications (sized b) (.comp (.comp .snd .snd) c) (m + 3 + 1) :=
  h.comp fun _ g => ⟨_, _, rfl, by obtain rfl := g.1; exact ⟨rfl, (le_pair (le_pair g.2).2).2⟩, le_rfl⟩
section
variable {y : Dig × List Dig × Option (B 2592)} [h : Ev E v y idsOf c m]
instance (priority := 1100) : Ev E v y.1 (sized 514) (.comp .fst c) (m + 1 + 1) :=
  h.comp fun _ g => ⟨_, _, rfl, by obtain rfl := g.1; exact fits y.1, le_rfl⟩
instance (priority := 1100) : Ev E v y.2.1 digs (.comp (.comp .fst .snd) c) (m + 3 + 1) :=
  h.comp fun _ g => ⟨_, _, rfl, by obtain rfl := g.1; exact many_snug (E := E) g.2.1, le_rfl⟩
instance (priority := 1100) : Ev E v y.2.2 absent (.comp (.comp .snd .snd) c) (m + 3 + 1) :=
  h.comp fun _ g => ⟨_, _, rfl, by obtain rfl := g.1; exact ⟨rfl, g.2.2⟩, le_rfl⟩
end
instance (priority := 1100) {y : Dig × List Dig × Option (B 2592)} [h : Ev E v y (sized b) c m] :
    Ev E v y.2.1 (sized b) (.comp (.comp .fst .snd) c) (m + 3 + 1) :=
  h.comp fun _ g => ⟨_, _, rfl, by obtain rfl := g.1; exact ⟨rfl, (le_pair (le_pair g.2).2).1⟩, le_rfl⟩
instance (priority := 1050) {y : Dig × List Dig × Option (B 2592)} [h : Ev E v y (sized b) c m] :
    Ev E v y.2.2 (sized b) (.comp (.comp .snd .snd) c) (m + 3 + 1) :=
  h.comp fun _ g => ⟨_, _, rfl, by obtain rfl := g.1; exact ⟨rfl, (le_pair (le_pair g.2).2).2⟩, le_rfl⟩
instance (priority := 1200) evBytesLength {y : Bytes} [h : Ev E v y (sized a) c m] [h' : Ev E v n (sized b) c' m'] :
    Ev E v (y.length = n) (sized 2) (ap .eq (ap .shr (span c) (.num 3)) c') (m + a + 2 * wd a + 17 + m' + 1 + (wd a + b) + 1) :=
  (Ev.want (e := y.length) (r := sized (wd a))).op .eq h' fun u u' hu hu' => ⟨⟨by simp [Op.run, hu.1, hu'.1, code],
    by simp only [Op.run]; split_ifs <;> decide⟩, Nat.add_le_add hu.2 hu'.2⟩

theorem exact_many [Data α] {r : _root_.Cost.Rep α} [s : _root_.Cost.Sub r exact] {l : List α} (h : Ev E v l (many r k) c m) :
    Ev E v l (coded fun l => l.length ≤ k) c m := h.as fun _ g => ⟨many_exact s.out g, g.1⟩
instance mkOne {K : Key} {d : Dig} {l : List Dig} {r} {c'' m''} [h : Ev E v K (sized a) c m] [h' : Ev E v d (sized b) c' m']
    [h'' : Ev E v l (many r k) c'' m''] [_root_.Cost.Sub r exact] [u : Le k 4] :
    Ev E v (⟨K, d, l⟩ : FirstEntry) one (.pair c (.pair c' c'')) (m + (m' + m'' + 1) + 1) :=
  (h.two (h'.two (exact_many h''))).as fun _ ⟨_, _, e, g, _, _, e', g', g''⟩ =>
    ⟨by rw [e, e', g.1, g'.1, g''.1]; rfl, g''.2.trans u.out⟩
instance mkSecond {ek : B 1568} {K : Key} [h : Field E v (ek, K) s c m] : Ev E v (⟨ek, K⟩ : SecondEntry x.G) (sized 12805) c m :=
  h.out.as fun _ g => ⟨g.1, g.1 ▸ Snug.out (E := E) (⟨ek, K⟩ : SecondEntry x.G)⟩
abbrev imgCode : Code := onSome .id (.num 0) (.pair (.num 1) (.pair (.comp .fst .snd) (.comp .snd .snd)))
theorem images_cert {y : Option (Dig × List Wide)} (h : Ev E v y (maybe (both (sized a) (many (sized b) k))) c m) :
    Ev E v y (coded fun y => ∀ z ∈ y, z.2.length ≤ k) (.comp imgCode c) (m + 24) :=
  (h.comp (m' := 23) fun w g => (Ev.caseOption (r' := coded fun y => ∀ z ∈ y, z.2.length ≤ k) id (ev_id g) ⟨_, _, rfl, ⟨rfl, nofun⟩, le_rfl⟩
    (m'' := 10) fun z => ⟨_, _, rfl, ⟨by
      change pair (num 1) (pair z.w.fst z.w.snd) = _; rw [z.ok.1.1, (code_of_many z.ok.2).1]; rfl,
      fun _ e => by cases e; exact z.ok.2.1⟩, by decide⟩).le (by decide)).le (by omega)
instance mkThird {t l : List Dig} {d : Dig} {o} {y : Option (Dig × List Wide)} {r r'} {k' k'' c₁ c₂ c₃ m₁ m₂ m₃} [h : Ev E v t (many r k) c m] [_root_.Cost.Sub r exact]
    [u : Le k 4] [h' : Ev E v d (sized a) c' m'] [h₁ : Ev E v l (many r' k') c₁ m₁] [_root_.Cost.Sub r' exact] [u' : Le k' 4] [h₂ : Ev E v o absent c₂ m₂]
    [h₃ : Ev E v y (maybe (both (sized a') (many (sized b) k''))) c₃ m₃] [u'' : Le k'' 10] :
    Ev E v (⟨t, d, l, o, y⟩ : ThirdEntry x.G) third (.pair c (.pair c' (.pair c₁ (.pair c₂ (.comp imgCode c₃)))))
      (m + (m' + (m₁ + (m₂ + (m₃ + 24) + 1) + 1) + 1) + 1) :=
  ((exact_many h).two (h'.two ((exact_many h₁).two (h₂.two (images_cert h₃))))).as
    fun _ ⟨_, _, e, g, _, _, e', g', _, _, e₁, g₁, _, _, e₂, g₂, g₃⟩ =>
      ⟨by rw [e, e', e₁, e₂, g.1, g'.1, g₁.1, g₂.1, g₃.1]; rfl, g.2.trans u.out, g₁.2.trans u'.out, g₂.2, fun z t => (g₃.2 z t).trans u''.out⟩
instance mkPub {K : Key} {d : Dig} {f g} {r} {c₁ c₂ m₁ m₂} [h : Ev E v K (sized a) c m] [h' : Ev E v d (sized b) c' m']
    [h₁ : Ev E v f (listed idsOf) c₁ m₁] [h₂ : Ev E v g (bySets r) c₂ m₂] [s : _root_.Cost.Sub r exact] :
    Ev E v (⟨K, d, f, g⟩ : Public x.G) public' (.pair c (.pair c' (.pair c₁ c₂))) (m + (m' + (m₁ + m₂ + 1) + 1) + 1) :=
  (h.two (h'.two (h₁.two h₂))).as fun _ ⟨_, _, e, t, _, _, e', t', _, _, e₁, t₁, t₂⟩ =>
    ⟨by rw [e, e', e₁, t.1, t'.1, listed_exact t₁, many_exact s.out t₂]; rfl, fun j => let ⟨_, u⟩ := listed_all t₁ j; u.2⟩
end Rime.Counted.Protocol
