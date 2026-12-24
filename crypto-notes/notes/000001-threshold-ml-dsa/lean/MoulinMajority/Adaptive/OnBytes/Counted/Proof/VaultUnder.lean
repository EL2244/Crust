import Cost.Proof.EachMore
import MoulinMajority.Adaptive.OnBytes.Counted.Proof.Code.Seat
import MoulinMajority.Counted.Proof.Programs.SafeParts
/-! # Calls of the vault to the steps and to the safe -/
open Cost
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 100000
set_option maxRecDepth 100000
set_option exponentiation.threshold 400
namespace MoulinMajority.Adaptive.OnBytes.Code.Safe
attribute [local instance] Bad.none
open Classical Shared.Games Shared.GamesMoulin Moulin.Proof MoulinMajority Cost.Val Common
open Cost.Data (code)
open scoped ENNReal MoulinMajority.Counted.Programs.Safe
variable {Q α γ ι : Type} {R : Q → Type} {δ : ℝ≥0∞} {E : Library} {v w : Val} {c c' c'' : Code} {a b m m' m'' n s β π : ℕ} {G : Setup}
  {φ : Fees} {B : ℕ} {ideal : Bool}
export MoulinMajority.Counted.Programs.Safe (size_lit asked evCode evIte exLe exAs exPure exBind exMap exIte tagged evNil evCons evPair evLe evBoth)
export MoulinMajority.Counted.Programs (many_imp picked)
export MoulinMajority.Adaptive.Code (size_le_of_lt range_size seat_size size_split list_size evTag evEnd ev_lower_fits ev_fin_fits fill twin sides mostly run_place
  nodup_seats card_old card_new length_dealers eraseList_made many_size)

def raised (U : Port Q R) : Port Q R := { U with fee := fun x => U.fee x + 70 }
theorem Sim.atop {U : Port Q R} {P : α → γ → ℕ → Prop} {p : Prog Q R α} {m : Cost.Run γ} (h : Sim δ (raised U) P p m) :
    Sim δ (atop E U) P (p.via fun y => .ask (.inl y) .ret) m := by
  induction h with
  | ret h => exact .ret h
  | ask hc _ ih => exact .ask hc ih
  | draw C b hC _ ih => exact .draw C b hC ih
  | alike h h' _ ih => exact .alike ⟨alike_via h.1 _, h.2.via _⟩ h' ih
abbrev lowPort (G : Setup) (β : ℕ) (φ : Fees) (B : ℕ) (ideal : Bool) : Port (StepCall G ⊕ SecretCall G) (Beneath G) := raised (beneathPort β φ B ideal)
theorem sec_tag {x : SecretCall G} (h : secCall β x w) : ∃ t < 32, w.fst = num t ∧ (t = 0 ↔ Linking.Sec.isOra x) := by
  cases x <;> simp only [secCall] at h
  all_goals first
    | exact ⟨_, by decide, h.1, by simp [Linking.Sec.isOra]⟩
    | (subst h; exact ⟨12, by decide, rfl, by simp [Linking.Sec.isOra]⟩)
    | (subst h; exact ⟨_, by decide, rfl, by simp [Linking.Sec.isOra]⟩)
    | (obtain ⟨_, rfl, -⟩ := h; exact ⟨_, by decide, rfl, by simp [Linking.Sec.isOra]⟩)
    | (obtain ⟨_, _, rfl, -⟩ := h; exact ⟨_, by decide, rfl, by simp [Linking.Sec.isOra]⟩)
    | (obtain ⟨_, _, _, rfl, -⟩ := h; exact ⟨_, by decide, rfl, by simp [Linking.Sec.isOra]⟩)
    | (obtain ⟨_, _, _, _, rfl, -⟩ := h; exact ⟨_, by decide, rfl, by simp [Linking.Sec.isOra]⟩)
abbrev sendCode (t : ℕ) (c : Code) : Code := .comp .ask (.comp (.pair .fst (.pair (.num t) .id)) c)
theorem exSec {x : SecretCall G} {y : α} {r : Cost.Rep α} (s : ℕ) (h : Ev E v y r c m) (H : ∀ w, r y w → secCall β x w ∧ w.size ≤ s) :
    Cost.Ex E δ (lowPort G β φ B ideal) v (safely x) (secReply B x) (sendCode 1 c) (m + s + secFee φ x + 100) :=
  exLe (asked (J := lowPort G β φ B ideal) (x := .inr x) (s := s + 12) (f := secFee φ x + 70) (y := y)
    (r := fun y u => ∃ w, r y w ∧ u = pair w.fst (pair (num 1) w)) (n := m + 6 + 1)
    (h.comp fun w p => ⟨_, _, rfl, ⟨w, p, rfl⟩, le_rfl⟩) (by
      rintro _ ⟨w, p, rfl⟩
      obtain ⟨t, ht, e, o⟩ := sec_tag (H w p).1
      have := Nat.size_le.2 (show t < 2 ^ 5 from ht); have := (H w p).2
      exact ⟨⟨_, rfl, ⟨w, (H w p).1, rfl⟩, by change w.fst = _ ↔ _; rw [e, num.injEq]; exact o⟩,
        by simp only [Val.size, e, Nat.size_one]; omega, le_rfl⟩)) (by omega)
theorem exBare {x : StepCall G} {y : α} {r : Cost.Rep α} (t s : ℕ) (h : Ev E v y r c m)
    (H : ∀ w, r y w → bareCall β ideal x w ∧ w.fst = num t ∧ w.size ≤ s) (o : t = 0 ↔ Beneath.isOra (.inl x) := by simp [Beneath.isOra, Move.isOra])
    (ht : t < 32 := by decide) : Cost.Ex E δ (lowPort G β φ B ideal) v (bare x) (bareReply B ideal x) (sendCode 0 c)
      (m + s + (beneathPort β φ B ideal).fee (.inl x) + 100) :=
  exLe (asked (J := lowPort G β φ B ideal) (x := .inl x) (s := s + 12) (f := (beneathPort β φ B ideal).fee (.inl x) + 70) (y := y)
    (r := fun y u => ∃ w, r y w ∧ u = pair w.fst (pair (num 0) w)) (n := m + 5 + 1)
    (h.comp fun w p => ⟨_, _, rfl, ⟨w, p, rfl⟩, le_rfl⟩) (by
      rintro _ ⟨w, p, rfl⟩
      obtain ⟨p₁, e, p₂⟩ := H w p
      have := Nat.size_le.2 (show t < 2 ^ 5 from ht)
      exact ⟨⟨_, rfl, ⟨w, p₁, rfl⟩, by change w.fst = _ ↔ _; rw [e, num.injEq]; exact o⟩,
        by simp only [Val.size, e, Nat.size_zero]; omega, le_rfl⟩)) (by omega)
theorem exSeq {J : Port Q R} {p : Prog Q R α} {q : Prog Q R γ} {g : α → γ → ι} {r : Cost.Rep α} {r' : Cost.Rep γ} {r'' : Cost.Rep ι}
    (h : Cost.Ex E δ J v p r c m) (h' : ∀ z : Held r, Cost.Ex E δ J (pair v z.w) q r' c' m')
    (h'' : ∀ (z : Held r) (z' : Held r'), Ev E (pair (pair v z.w) z'.w) (g z.a z'.a) r'' c'' m'') :
    Cost.Ex E δ J v (g <$> p <*> q) r'' (.comp (.comp c'' (.pair .id c')) (.pair .id c)) (m + (m' + m'' + 3) + 3) :=
  exAs (p >>= fun x => g x <$> q) (bind_bind _ _ _) (exBind h fun z => exMap (h' z) (h'' z))
theorem exMapM {J : Port Q R} {f : α → Prog Q R γ} {l : List α} {r : Cost.Rep α} {r' : Cost.Rep γ} (h : Ev E v l (many r n) c m)
    (h' : ∀ z : Held r, Cost.Ex E δ J (pair v z.w) (f z.a) r' c' m') : Cost.Ex E δ J v (l.mapM f) (many r' n)
      (.comp (walk .snd (.num 0) (.pair .snd (.comp .snd .fst))) (.pair .id (foldCode c (.num 0) (consIn c'))))
      (m + n * (m' + 2 * n.size + 61) + 40) :=
  exLe (Ex.mapM (s := fun _ => r') (s' := fun _ => many r' n) (e := ⟨rfl⟩) (e' := ⟨rfl⟩) (h := h) (h' := h')
    (h'' := fun _ => inferInstance)) (by ring_nf; omega)

theorem common_size {x : Broadcast G} (h : common β x w) : w.size ≤ 2 ^ 41 + 2 * β := by
  obtain ⟨a, b, c, d, e, f, g, h, i, rfl, h1, h2, h3, h4, h5, h6, h7, h8, y, -, h9⟩ := h
  have := h1.1.2; have := h2.1.2; have := h3.1; have := h4.1; have := h7.1; have := h8.1.2; have := h9.2
  have : e.size ≤ 8 * 64 + 2 := h5 ▸ Small.out (α := Fin 64 → Fin 256) x.sid
  have : f.size ≤ 2 ^ 10 := h6.1 ▸ range_size h6.2
  simp only [tuple, List.foldr, Val.size, Nat.size_zero]; omega
theorem priv_size [Fair G] {x : Private G} (h : priv x w) : w.size ≤ 2 ^ 45 + 2 ^ 41 := by
  obtain ⟨a, b, c, rfl, h1, h2, h3⟩ := h
  have := h1.2; have := h2.1.1; have := h2.2.1.1; have : c.size ≤ 2 ^ 17 := Narrow'.out _ _ h3
  rw [h2.2.2]; simp only [tuple, List.foldr, Val.size, Nat.size_zero]; omega
theorem privE_size [Fair G] {x : Private G} (h : privE x w) : w.size ≤ 2 ^ 45 + 2 ^ 41 := by
  obtain ⟨a, b, c, rfl, h1, h2, h3⟩ := h
  have := h1.2; have := h2.1.1; have := h2.2.1.1; have : c.size ≤ 2 ^ 17 := Narrow'.out _ _ h3
  rw [h2.2.2]; simp only [tuple, List.foldr, Val.size, Nat.size_zero]; omega
theorem sec_size [Fair G] {x : SecretCall G} (h : secCall β x w) (e : x.kept = false) : w.size ≤ 2 * big β + 2 ^ 16 := by
  have : 2 * β ≤ big β := by unfold big; omega
  have key {t} (h : w.fst = num (t + 1)) (l : t + 1 < 2 ^ 5) : w.size ≤ w.snd.size + 7 := by
    have := Nat.size_le.2 l; rw [tagged h]; simp only [Val.size, Val.snd]; omega
  cases x <;> try cases e
  case ask f =>
    have := h.2.2
    rw [size_split (.inr (by rw [h.2.1]; cases f <;> exact Val.noConfusion)), h.1]; simp only [Val.size, Nat.size_zero]; omega
  case hash => have := key h.1 (by decide); have := h.2.2; omega
  case hedge => have := key h.1 (by decide); have := Narrow'.out _ _ h.2; omega
  case enc => have := key h.1 (by decide); have := h.2.2; omega
  case nonce | seed => exact h ▸ le_add_left (by decide)
  case source j => have := seat_size j; rw [show w = pair (num 12) (code j) from h]; norm_num [Val.size, size_lit]; omega
  case pair j _ _ _ _ =>
    obtain ⟨_, _, _, _, rfl, p, p', q, q'⟩ := h
    have := seat_size j; have := p.2; have := p'.2; have := q.1.2; have := q'.1.2; norm_num [tuple, Val.size, size_lit]; omega
  case outside j _ _ =>
    obtain ⟨_, _, rfl, p, q⟩ := h
    have := seat_size j; have := p.2; have := q.1.2; norm_num [tuple, Val.size, size_lit]; omega
  case run | tag => obtain ⟨_, _, rfl, p, q⟩ := h; have := p.2; have := q.1.2; norm_num [tuple, Val.size, size_lit]; omega
  case check =>
    obtain ⟨_, _, _, rfl, p, q, q'⟩ := h; have := p.2; have := q.1.2; have := q'.2; norm_num [tuple, Val.size, size_lit]; omega
  case refused => obtain ⟨_, _, rfl, p, q⟩ := h; have := p.2; have := q.2; norm_num [tuple, Val.size, size_lit]; omega
  case commitHash _ z _ =>
    obtain ⟨_, _, rfl, p, q⟩ := h; have := p.2; have := q.1.2; have := Small.out z; norm_num [tuple, Val.size, size_lit]; omega

def looks [Data α] [BEq α] (D : ℕ) (r : Cost.Rep γ) : Cost.Rep (List (α × γ)) := fun l w =>
  w.size ≤ D ∧ ∀ x, (l.lookup x).elim (w.get (code x).path = num 0) fun y => r y (w.get (code x).path)
theorem evLooks [Data α] [i : Inj α] [BEq α] [LawfulBEq α] {l : List (α × γ)} {r : Cost.Rep γ} [N : Narrow' r s]
    (h : Ev E v l (many (Cost.both (sized b) r) n) c m) : Ev E v l (looks (n * (4 * b + s) + 1) r)
      (walk (walk c (.num 0) (.pair .snd (.comp .snd .fst))) (.num 0) (ap .put (.comp .snd .fst) .snd))
      (m + n * (2 * b + 2 * n.size + 57) + 40) :=
  (Ev.walk (l := l.reverse) (x := ()) (s₀ := fun _ w => w = num 0) (m'' := 2 * b + 6)
    (fun d t => looks (d.length * (4 * b + s) + 1) r d.reverse t) inferInstance evEnd
    (fun _ e => e ▸ ⟨by simp [Val.size], fun _ => get_zero _⟩) (fun d y _ _ u t p q => ⟨_, _, rfl, by
      have := size_put u.snd u.fst.path t; have := length_path u.fst; have := p.1.2; have := N.out _ _ p.2; have := q.1
      refine ⟨by change (t.put u.fst.path u.snd).size ≤ _; rw [List.length_append, Nat.add_mul]; simp only [List.length_singleton]; omega,
        fun x => ?_⟩
      change Option.elim _ ((t.put u.fst.path u.snd).get _ = _) fun y => r y ((t.put u.fst.path u.snd).get _)
      rw [p.1.1, get_put, List.reverse_append, List.reverse_singleton, List.singleton_append, List.lookup_cons]
      by_cases e : x = y.1
      · simpa [e] using p.2
      · rw [if_neg fun g => e (i.out g), beq_false_of_ne e]; exact q.2 x,
      by have := p.1.2; change 3 + 1 + 1 + 2 * u.fst.size + 1 ≤ _; omega⟩) fun _ p => by
      rw [List.reverse_reverse, List.length_reverse] at p
      exact ⟨p.1.trans (Nat.succ_le_succ (Nat.mul_le_mul_right _ h.long)), p.2⟩).le (by ring_nf; omega)
theorem lookup_zip [BEq α] [LawfulBEq α] {x : α} : ∀ {l : List α} (y : List γ), x ∈ l → (l.zip y).lookup x = y[l.idxOf x]?
  | _ :: _, [], _ => by simp
  | a :: l, b :: y, h => by
    by_cases e : x = a
    · simp [e]
    · rw [List.zip_cons_cons, List.lookup_cons, beq_false_of_ne e, List.idxOf_cons_ne _ (Ne.symm e)]
      exact lookup_zip y ((List.mem_cons.1 h).resolve_left e)
theorem evAt {t : Task G} {f : Party G → γ} {j : Party G} {r : Cost.Rep γ} (h : Ev E v f (atSeats t r) c m) (h' : Ev E v j (sized b) c' m')
    (e : j ∈ seats t) : Ev E v (f j) r (ap .get c c') (m + m' + 1 + 2 * b + 1) :=
  Ev.op .get h h' fun _ _ p q => ⟨q.1 ▸ p j e, Nat.mul_le_mul_left 2 q.2⟩
theorem uses_length : uses.length = 38 := by rw [uses, Finset.length_toList]; decide
theorem uses_made : Made 500 fun c => ∀ E v, Ev E v uses (many (sized 11) 38) c 500 :=
  have e : (code uses).size ≤ 500 := (list_size (b := 11) fun u _ => Small.out u).trans (by rw [uses_length]; decide)
  ⟨quote (code uses), fun E v => ⟨_, _, run_quote E v _, uses_length ▸ many_code fun u _ => ⟨rfl, Small.out u⟩, e⟩, (size_quote _).trans_le e⟩
def spots : List (Use × Bool) := uses ×ˢ [false, true]
theorem spots_length : spots.length = 76 := by rw [spots, List.length_product, uses_length]; rfl
theorem spots_made : Made 1200 fun c => ∀ E v, Ev E v spots (many (sized 14) 76) c 1200 :=
  have s (x : Use × Bool) : (code x).size ≤ 14 := Small.out x
  have e : (code spots).size ≤ 1200 := (list_size fun u _ => s u).trans (by rw [spots_length]; decide)
  ⟨quote (code spots), fun E v => ⟨_, _, run_quote E v _, spots_length ▸ many_code fun u _ => ⟨rfl, s u⟩, e⟩, (size_quote _).trans_le e⟩
theorem noPair_made : Made 200 fun c => ∀ E v, Ev E v (0 : Pair) (pairs 70) c (2 ^ 18) :=
  ⟨_, fun E v => ((ev_lower_fits (f := fun _ => (0 : ℤ)) (r := sized 3) (N := 1536) (n := 1536) (d := .num 1536)
    ⟨_, _, rfl, ⟨rfl, le_rfl⟩, le_rfl⟩ (c := .pair (.num 0) (.num 0)) (m := 3) fun _ _ => ⟨_, _, rfl, ⟨rfl, le_rfl⟩, le_rfl⟩).comp
    (c' := .pair .id .id) fun w p => ⟨_, _, rfl, ⟨⟨fun i => sized_le (by decide) (p.1 i (by omega)), fun i => sized_le (by decide)
      (p.1 i i.isLt)⟩, by have := p.2; change w.size + w.size + 1 ≤ _; omega⟩, le_rfl⟩).le (by decide +kernel),
    Sized.out.trans (by decide +kernel)⟩
theorem evDiths {d : ℕ → Pair} (h : ∀ i : Held (upto 64), i.a < 64 → Ev E (pair v i.w) (d i.a) (pairs 70) c m) :
    Ev E v d diths (fill (.num 64) c) (64 * m + 2 ^ 12) :=
  (ev_lower_fits (N := 64) (n := 64) (d := .num 64) ⟨_, _, rfl, ⟨rfl, le_rfl⟩, le_rfl⟩ h).mono
    (fun _ p => ⟨p.2.trans (by decide), p.1⟩) (by norm_num [size_lit]; omega)
theorem flag_made (x : Bool) : Made 2 fun c => ∀ E v, Ev E v x (sized 2) c 2 :=
  ⟨.num x.toNat, fun _ _ => ⟨_, _, rfl, ⟨rfl, Small.out x⟩, Small.out x⟩, Small.out x⟩
end MoulinMajority.Adaptive.OnBytes.Code.Safe
