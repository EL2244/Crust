import Gyre.Records.Witness.TypedPaths
/-! # The rows of the code, and a bound on the calls of each move -/
noncomputable section
namespace Gyre.Records.Typed.Witness
open Common Gyre.Circuit Classical Finset
open Gyre.Engine (Setup Party Suite Members)
open Gyre.Reshare (Committee)
open Gyre.Keyed (Key Digest Nil closed)
variable {p : Setup} {π : Primitives} {α β γ : Type}

/-! ## Rows -/
/-- The rows of a dealing as the code counts them: the values of the task over the values of one row, rounded up. The table reads the
threshold, the bound, the kind of task and its size from the setting. A signing divides by the number of listed members less the bound. -/
def coded (Γ : Suite) (n : Option ℕ) (m : ℕ) : ℕ :=
  let s := (n.getD 0).unpair.1.unpair.1; let T := s.unpair.1.unpair.1; let f := s.unpair.1.unpair.2; let k := s.unpair.2
  if k = 0 then (2944 + 11544) ⌈/⌉ (T - f) else if k % 2 = 1 then (2944 + k / 2 * Γ.len) ⌈/⌉ (m - f) else ((k / 2 - 1) * 1280) ⌈/⌉ (T - f)
theorem coded_blind {Γ : Suite} (h : p.used = coded Γ) : Blind p := fun r x m => by simp only [h, coded, Option.getD_some, Nat.unpair_pair]
theorem coded_keygen (Γ : Suite) (n) (c c' : Committee p) (x m : ℕ) :
    coded Γ (some (Nat.pair (setting (.keygen n) c c') x)) m = (2944 + 11544) ⌈/⌉ (c.T - c.f) := by
  simp only [coded, setting, Option.getD_some, Nat.unpair_pair, if_true]
theorem coded_sign (Γ : Suite) (name : Digest) (w B : ℕ) (c c' : Committee p) (x m : ℕ) :
    coded Γ (some (Nat.pair (setting (.sign name w B) c c') x)) m = (2944 + B * Γ.len) ⌈/⌉ (m - c.f) := by
  simp only [coded, setting, Option.getD_some, Nat.unpair_pair]
  rw [if_neg (by omega), if_pos (by omega), show (2 * B + 1) / 2 = B by omega]
theorem coded_reshare (Γ : Suite) (name : Digest) (n) (c c' : Committee p) (x m : ℕ) :
    coded Γ (some (Nat.pair (setting (.reshare name n) c c') x)) m = (c'.f * 1280) ⌈/⌉ (c.T - c.f) := by
  simp only [coded, setting, Option.getD_some, Nat.unpair_pair]
  rw [if_neg (by omega), if_neg (by omega), show (2 * c'.f + 2) / 2 - 1 = c'.f by omega]
/-- The rows of a task under this table, within the cap of the setup. -/
theorem rows_coded {Γ : Suite} (h : p.used = coded Γ) (d : Duty p π) (M : Hellos p π) : d.rows M = min p.rows (match d.job with
    | .keygen _ => (2944 + 11544) ⌈/⌉ (d.who.com.T - d.who.com.f)
    | .sign _ _ B => (2944 + B * Γ.len) ⌈/⌉ (#{i | (M i).isSome} - d.who.com.f)
    | .reshare .. => (d.next.com.f * 1280) ⌈/⌉ (d.who.com.T - d.who.com.f)) := by
  rw [Duty.rows, h]
  cases d.job
  exacts [congrArg _ (coded_keygen ..), congrArg _ (coded_sign ..), congrArg _ (coded_reshare ..)]
/-- The rounded rows hold the values. -/
theorem ceil_room {a b c : ℕ} (hb : 0 < b) (h : b ≤ c) : a ≤ a ⌈/⌉ b * c :=
  (le_smul_ceilDiv hb).trans (by rw [smul_eq_mul, mul_comm]; exact Nat.mul_le_mul_left _ h)
/-- For attempts of at most 155,759 values, as in both circuits, `2 ^ 23` rows suffice for up to 64 attempts and new bounds up to 64. -/
theorem coded_le {Γ : Suite} (hΓ : Γ.len ≤ 155759) {c c' : Committee p} (ok : c.Ok) (one : 1 ≤ c.f) (hf : c'.f ≤ 64) {job : Job}
    (hB : ∀ name w B, job = .sign name w B → B ≤ 64) (x : ℕ) {m : ℕ} (hm : c.T ≤ m) :
    coded Γ (some (Nat.pair (setting job c c') x)) m ≤ 2 ^ 23 := by
  have := ok.2.1
  have two {a b : ℕ} (hb : 2 ≤ b) (ha : a ≤ 2 ^ 24) : a ⌈/⌉ b ≤ 2 ^ 23 := (ceilDiv_le_iff_le_mul (by omega)).2 (by omega)
  cases job with
  | keygen => rw [coded_keygen]; exact two (by omega) (by omega)
  | sign name w B => rw [coded_sign]; have := Nat.mul_le_mul (hB _ _ _ rfl) hΓ; exact two (by omega) (by omega)
  | reshare name => rw [coded_reshare]; exact two (by omega) (by omega)

/-! ## Calls -/
section Tools
variable {Q : Type} {R : Q → Type} {o : Q → Bool}
theorem calls_closed (c : Prog Empty Nil α) : (closed c : Prog Q R α).Calls o 0 := by
  induction c with
  | ret a => trivial
  | draw l k ih => exact ih
  | ask x => exact x.elim
theorem calls_elim {a : Option γ} {v : α} {f : γ → Prog Q R α} {m} (h : ∀ x, (f x).Calls o m) : (a.elim (pure v) f).Calls o m := by
  cases a; exacts [trivial, h _]
theorem calls_none {n} {f : Fin n → Prog Q R α} (h : ∀ i, (f i).Calls o 0) : (each n f).Calls o 0 := .each h
theorem calls_mapM {f : γ → Prog Q R α} {m n} (h : ∀ x, (f x).Calls o m) {l : List γ} (hl : l.length ≤ n) : (l.mapM f).Calls o (n * m) := by
  refine .mono (a := l.length * m) ?_ (Nat.mul_le_mul_right _ hl)
  clear hl
  induction l with
  | nil => trivial
  | cons a l ih =>
    rw [List.mapM_cons]; exact .bind_le (b := l.length * m + 0) (h _) (fun _ => ih.bind fun _ => trivial) (by simp [Nat.succ_mul, add_comm])
theorem calls_foldlM {f : α → γ → Prog Q R α} {m n} (h : ∀ a x, (f a x).Calls o m) {l : List γ} (hl : l.length ≤ n) (a) :
    (l.foldlM f a).Calls o (n * m) := by
  refine .mono (a := l.length * m) ?_ (Nat.mul_le_mul_right _ hl)
  clear hl
  induction l generalizing a with
  | nil => trivial
  | cons x l ih => rw [List.foldlM_cons]; exact .bind_le (h ..) ih (by simp [Nat.succ_mul, add_comm])
end Tools
/-- The code calls the oracle at most `n` times. -/
abbrev Asks (c : Code p π α) (n : ℕ) : Prop := c.Calls Sum.isRight n
variable (enc : Use × Digest → Bytes) (mat : Rho → Vec 6 Fq → List Fq) (Γ : Suite) (H : Bytes → Out) (E : Rho → Mat)
theorem card_le (G : Finset (Party p)) : #G ≤ p.N := (card_le_univ G).trans_eq (Fintype.card_fin _)
theorem roll_le (c : Committee p) (M : Members p) : (roll c M).length ≤ p.N := by
  rw [roll, List.length_mergeSort]; exact (List.length_filter_le ..).trans_eq List.length_finRange
theorem asks_ask (x : In p π) : Asks (ask x) 1 := .call_one _
theorem asks_hash (x : Node p π) : Asks (hash x) 1 := .call_one _
theorem asks_use (x : Service p.N π) (m) : Asks (use x) m := .call_zero rfl m
theorem asks_checked (c : Record p π) (i u d) (s : Option π.sig.Sig) (m) : Asks (checked enc c i u d s) m :=
  calls_elim fun _ => .ite trivial (asks_use ..)
theorem asks_signedBy (c i u s) (x : Node p π) : Asks (signedBy enc c i u x s) 1 := .bind (b := 0) (asks_hash _) fun _ => asks_checked ..
theorem asks_signOn (i u) (x : Node p π) : Asks (signOn enc i u x) 1 := .bind (b := 0) (asks_hash _) fun _ => asks_use ..
theorem asks_gamma (sid i d) : Asks (gamma (p := p) (π := π) sid i d) 2 := .bind (b := 1) (asks_hash _) fun _ => asks_ask _
theorem asks_tags (x : Proc p π) (sid y) : Asks (tagsOn x sid y) (p.N * 2) :=
  .each fun _ => calls_elim fun _ => .bind (b := 1) (asks_ask _) fun _ => .map (asks_ask _)
theorem asks_valid (x : Proc p π) (b y τ) : Asks (valid enc x b y τ) (p.N * 2) := .map <| .each fun i => .ite trivial <| by
  split
  exacts [.bind (b := 1) (asks_ask _) fun _ => .map (asks_ask _), asks_checked .., trivial]
theorem asks_part (x : Proc p π) (sid d G b a) : Asks (part x sid d G b a) (p.N * 3) := by
  unfold part
  refine calls_foldlM (fun _ _ => ?_) ((length_toList _).trans_le (card_le _)) _
  exact .bind (b := 2) (asks_ask _) fun _ => .bind (b := 1) (asks_ask _) fun _ => .bind (b := 0) (asks_ask _) fun _ => trivial
theorem asks_linkTo (σ : Drawn p π) (a i u c ek) : Asks (linkTo σ a i u c ek) 0 := by
  have h (g b) : Asks (linkAt (π := π) c i g b) 0 := by unfold linkAt; cases seatOf π c i; exacts [trivial, asks_use ..]
  unfold linkTo; split; exacts [h .., h .., asks_use ..]
theorem asks_named (c : Record p π) : Asks (named c) 2 := .bind (b := 1) (asks_hash _) fun _ => .map (asks_hash _)
theorem asks_sound (u) (c : Record p π) (s) : Asks (sound enc u c s) (p.N * 1) := .map (.each fun _ => .ite (asks_signedBy ..) trivial)
theorem asks_deal (σ) (x : Proc p π) (M a o) : Asks (deal enc σ x M a o) (p.N * p.N + 5 * p.N + 4) := by
  refine .bind_le (a := p.N * 1 + (p.N * (p.N * 1) + 0)) (b := 4 * p.N + 4) (.bind (.each fun _ => calls_elim fun _ => asks_signedBy ..) fun _ =>
    .bind (.each fun _ => .each fun _ => calls_elim fun _ => .map (asks_signedBy ..)) fun _ => trivial) (fun _ => .ite trivial ?_) (by simp; omega)
  refine .bind_le (b := 4 * p.N + 3) (asks_hash _) (fun _ => .sample_bind fun _ => ?_) (by omega)
  refine .bind_le (b := 4 * p.N + 3) (calls_none fun l => by split; exacts [trivial, asks_linkTo .., trivial]) (fun _ => .ite trivial ?_) (by omega)
  exact .mono (.bind (.each fun _ => .ite (asks_ask _) trivial) fun _ => .bind (.each fun _ => .ite (.map (asks_ask _)) trivial) fun _ =>
    .bind (.each fun _ => calls_elim fun _ => .map (.map (asks_ask _))) fun _ => .bind (calls_mapM (fun _ => asks_hash _) (roll_le ..)) fun _ =>
    .bind (asks_gamma ..) fun _ => .bind (asks_signOn ..) fun _ => .pure _ 0) (by omega)
theorem asks_test (x : Proc p π) (b D h w s a) : Asks (test enc mat x b D h w s a) (7 * p.N + 2) := by
  refine .bind_le (b := 6 * p.N + 2) (.map (.each fun _ => calls_elim fun _ => asks_signedBy ..)) (fun _ => .ite trivial ?_) (by omega)
  refine .bind_le (a := p.N * 1 + (p.N * 2 + 0)) (b := 3 * p.N + 2) (.bind (.each fun _ => asks_hash _) fun _ =>
    .bind (.each fun _ => .ite (calls_elim fun _ => asks_gamma ..) trivial) fun _ => .pure _ 0) (fun _ => .ite trivial ?_) (by omega)
  refine .bind_le (b := p.N + 2) (.each (a := 2) fun _ => calls_elim fun _ => ?_) (fun _ => .ite ?_ ?_) (by omega)
  · unfold unmask
    dsimp only
    split <;> exact .bind (a := 0) (b := 2) (by first | exact asks_use .. | trivial) fun _ => .bind (b := 1) (asks_ask _) fun _ =>
      .bind (b := 0) (asks_ask _) fun _ => trivial
  · exact .bind_le (b := 0) (.each (a := 1) fun _ => .ite (asks_signOn ..) trivial) (fun _ => trivial) (by omega)
  · refine .bind_le (b := 2) (.each (a := 1) fun _ => by split; exacts [.map (asks_ask _), trivial]) (fun _ => .ite ?_ trivial) (by omega)
    split
    exacts [.mono (.map (asks_hash _)) one_le_two, .bind (b := 1) (.map (asks_hash _)) fun _ => .map (asks_hash _)]
theorem asks_sharing (l n sid V v) : Asks (sharing (p := p) (π := π) l n sid V v) 2 := .bind (b := 1) (asks_hash _) fun _ => asks_hash _
theorem asks_allowed (c : Record p π) (a k m) (σ : Option (Sigs p π)) : Asks (allowed enc c a k m σ) 1 := by
  cases σ
  exacts [.map (asks_hash _), .bind (b := 0) (asks_hash _) fun _ => .map (calls_none fun _ => asks_checked ..)]
theorem asks_signGifts (i) (d : Duty p π) (sid V a) : Asks (signGifts enc i d sid V a) (p.N * 1 + 1) :=
  .bind (calls_mapM (fun _ => calls_elim fun _ => asks_hash _) (roll_le ..)) fun _ => .bind (b := 0) (asks_signOn ..) fun _ => trivial
/-- A bound on the calls of one move. -/
def most (p : Setup) : ℕ := 3 * (p.N * p.N) + 7 * p.N + 8
theorem asks_step (n) (x : Proc p π) (b mv s) : Asks (step enc mat Γ H E n x b mv s) (most p) := by
  unfold step most
  generalize place Γ H E x = pl
  obtain ⟨c, locked⟩ := pl
  dsimp only
  split
  · split
    · exact .bind_le (b := 1) (asks_signedBy ..) (fun _ => .ite trivial (.bind (b := 0) (.map (asks_ask _)) fun _ => trivial)) (by omega)
    · trivial
  · exact .ite (.map (asks_use ..)) trivial
  · exact .bind_le (asks_hash _) (fun _ => .ite trivial (.map (asks_tags ..))) (by omega)
  · exact .bind_le (b := p.N * 2 + 0) (asks_hash _) (fun _ => .bind (asks_valid ..) fun _ => trivial) (by omega)
  · exact .ite trivial (.map (.mono (asks_test ..) (by omega)))
  split
  swap; · trivial
  split
  · refine .bind_le (b := p.N * (p.N * 3) + 0) (calls_mapM (m := 1) (n := p.N) (fun _ => calls_elim fun _ => asks_hash _) (by simpa using card_le _))
      (fun _ => ?_) (by rw [← mul_assoc]; omega)
    split
    swap; · trivial
    refine .ite trivial (.bind (calls_mapM (fun _ => ?_) (by simpa using card_le _)) fun _ => trivial)
    split
    exacts [.ite (asks_part ..) trivial, trivial]
  · split
    exacts [.ite (.mono (.map (.map (asks_hash _))) (by omega)) trivial, trivial]
  · split
    exacts [.bind_le (asks_ask _) (fun _ => .map (.map (asks_hash _))) (by omega), trivial]
  · refine .bind_le (b := p.N * 2) (asks_hash _) (fun _ => ?_) (by omega)
    split
    exacts [.map (asks_tags ..), trivial]
  · refine .bind_le (b := p.N * 2 + 1) (asks_hash _) (fun _ => ?_) (by omega)
    split
    exacts [.bind (asks_valid ..) fun _ => .ite (.map (.map (asks_hash _))) trivial, trivial]
  · refine .bind_le (b := 1) (asks_allowed ..) (fun _ => ?_) (by omega)
    split
    exacts [.ite (.map (.map (asks_hash _))) trivial, trivial]
  · refine .bind_le (b := p.N * 2 + 2) (asks_sharing ..) (fun _ => ?_) (by omega)
    split
    · exact .bind (asks_tags ..) fun _ => trivial
    · refine .bind_le (b := p.N * 2 + 2) (.map (calls_none fun _ => .ite (asks_linkTo ..) trivial)) (fun _ => ?_) (by omega)
      split
      swap; · trivial
      exact .mono (.bind (.each fun _ => calls_elim fun _ => .map (asks_ask _)) fun _ => .bind (.map (asks_hash _)) fun _ =>
        .bind (asks_signGifts ..) fun _ => .pure _ 0) (by omega)
    · exact .bind_le (b := 0) (.map (asks_hash _)) (fun _ => trivial) (by omega)
    · trivial
  · refine .bind_le (b := p.N * 2 + 3) (.each fun _ => asks_sharing ..) (fun _ => ?_) (by omega)
    split
    swap; · trivial
    refine .bind (asks_valid ..) fun _ => .ite trivial (.bind (b := 2) (.map (asks_hash _)) fun _ => ?_)
    split
    exacts [.bind (b := 1) (asks_hash _) fun _ => .bind (b := 0) (asks_hash _) fun _ => trivial, trivial]
  · trivial
theorem asks_enlist (σ : Drawn p π) (disk i job c s) : Asks (enlist enc σ disk i job c s) (p.N + 4) := by
  have held (o : Option (Held p π)) (f : Held p π → Node p π) (g : Held p π → Digest → Node p π) (k : Held p π → Digest → Digest → Option (Duty p π)) :
      Asks (o.elim (pure none) fun a => hash (f a) >>= fun d => hash (g a d) >>= fun t => pure (k a d t)) 2 :=
    calls_elim fun _ => .bind (b := 1) (asks_hash _) fun _ => .bind (b := 0) (asks_hash _) fun _ => trivial
  unfold enlist
  dsimp only
  split
  · exact .bind_le (b := 0) (held ..) (fun _ => trivial) (by omega)
  · exact .bind_le (b := p.N * 1 + (1 + 0)) (asks_named _) (fun _ => .bind (asks_sound ..) fun _ =>
      .ite (.bind (.map (asks_hash _)) fun _ => trivial) trivial) (by omega)
  · exact .bind_le (b := p.N * 1 + (2 + 0)) (asks_named _) (fun _ => .bind (asks_sound ..) fun _ =>
      .ite (.bind (held ..) fun _ => trivial) trivial) (by omega)
theorem asks_welcome (σ : Drawn p π) (disk j who key c s sid V g n) : Asks (welcome enc σ disk j who key c s sid V g n) (3 * p.N + 7) := by
  refine .bind_le (b := 3 * p.N + 5) (asks_named _) (fun _ => .bind_le (b := 3 * p.N + 3) (asks_named _) (fun _ => ?_) (by omega)) (by omega)
  dsimp only
  split
  swap; · trivial
  exact .bind_le (b := 1 + (1 + (p.N * 2 + (1 + 0)))) (asks_sound ..) (fun _ => .ite trivial <| .bind (asks_hash _) fun _ => .bind (asks_hash _) fun _ =>
    .bind (.each fun _ => calls_elim fun _ => .bind (b := 1) (asks_hash _) fun _ => .bind (b := 0) (asks_signedBy ..) fun _ => trivial) fun _ =>
    .bind (asks_hash _) fun _ => trivial) (by omega)
variable [Inhabited π.kem.EK]
/-- Each move makes at most `most p` calls of the oracle, in each state. -/
theorem drive_calls (pub) (mv : Move p π) (s) : Asks (drive enc mat Γ H E pub mv s) (most p) := by
  unfold drive
  split
  · refine .bind_le (a := 1 + 1) (b := 1) (.bind (calls_elim fun _ => asks_hash _) fun _ => asks_hash _) (fun _ => ?_) (by unfold most; omega)
    split
    swap; · trivial
    refine .bind (a := 0) (b := 1) (asks_use ..) fun _ => ?_
    exact .bind (b := 0) (asks_signOn ..) fun _ => trivial
  · exact .map (asks_use ..)
  · exact .ite trivial <| .bind_le (b := 1 + 0) (asks_hash _) (fun _ => .bind (asks_signOn ..) fun _ => trivial) (by unfold most; omega)
  · refine .bind_le (b := 2) (asks_enlist ..) (fun _ => ?_) (by unfold most; omega)
    split
    swap; · trivial
    refine .ite trivial (.bind (a := 0) (b := 2) (calls_closed _) fun _ => ?_)
    exact .bind (b := 1) (asks_ask _) fun _ => .bind (b := 0) (asks_signOn ..) fun _ => trivial
  · refine .bind_le (b := p.N * 1 + 1) (asks_welcome ..) (fun _ => ?_) (by unfold most; omega)
    split
    swap; · trivial
    refine .bind (.each fun _ => calls_elim fun _ => .bind (a := 0) (b := 1) (asks_use ..) fun _ => ?_) fun _ => ?_
    · exact .bind (b := 0) (asks_ask _) fun _ => trivial
    split
    exacts [.map (.map (asks_signOn ..)), trivial]
  · trivial
  · split
    exacts [.mono (.map (asks_hash _)) (by unfold most; omega), trivial]
  · exact .mono (.map (asks_deal ..)) (by unfold most; omega)
  · exact calls_elim fun _ => asks_step ..
  · trivial
/-- Each adversary with `q` queries and `a` moves meets the count. -/
theorem counted_of {𝒜 : Adversary p π} {q a : ℕ} (h : ∀ k, (𝒜 k).Calls Sum.isLeft q ∧ (𝒜 k).Calls Sum.isRight a) :
    Counted enc mat Γ H E 𝒜 (q + most p * a) a := fun k => by
  refine ⟨?_, (h k).1.mono (Nat.le_add_right ..), (h k).2⟩
  have := Prog.Calls.serve_two (o := Sum.isLeft) (o' := Sum.isRight) (k := 1) (k' := most p) (h := answer enc mat Γ H E k) (fun x s => by
    rcases x with x | x
    · cases x <;> first | trivial | exact .map (asks_ask _)
    · exact drive_calls ..) (h k).1 ((h k).2.of_le fun x => by cases x <;> simp) ⟨[], [], [], [], []⟩
  rwa [one_mul] at this
/-- The adversary that makes the moves `l` and returns `out`. -/
def script (l : List (Move p π)) (out : Digest × Bytes × Sig) : Adversary p π := fun _ => (fun _ => out) <$> plays l
omit [Inhabited π.kem.EK] in
theorem plays_calls (l : List (Move p π)) : (plays l).Calls Sum.isLeft 0 ∧ (plays l).Calls Sum.isRight l.length := by
  refine ⟨?_, ?_⟩ <;> induction l with
  | nil => trivial
  | cons mv l ih => exact ⟨by simp, fun _ => Prog.Calls.map (by simpa using ih)⟩
theorem script_counted (l : List (Move p π)) (out) : Counted enc mat Γ H E (script l out) (most p * l.length) l.length := by
  simpa using counted_of enc mat Γ H E (q := 0) (𝒜 := script l out) fun _ => ⟨(plays_calls l).1.map, (plays_calls l).2.map⟩
/-- With the rows of the code for any circuit, each adversary with at most `2 ^ 249` queries and `2 ^ 200` moves meets the premises. -/
theorem fair_of {enc₀ : Text p π.bare → Bytes} (hN : p.N ≤ 2 ^ 20) (hr : p.rows ≤ 2 ^ 24) (hs : π.slots ≤ 2 ^ 40) (hT : p.T ≤ 2 ^ 20)
    (ht : p.T ≤ π.seats) [Countable π.kem.EK] [Countable π.sig.PK]
    {Γ' : Suite} (hu : p.used = coded Γ') (he : enc.Injective) (he₀ : enc₀.Injective) {𝒜 : Adversary p π} {q a : ℕ}
    (h : ∀ k, (𝒜 k).Calls Sum.isLeft q ∧ (𝒜 k).Calls Sum.isRight a) (hq : q ≤ 2 ^ 249) (ha : a ≤ 2 ^ 200) :
    Fair p π enc enc₀ mat Γ H E 𝒜 (q + most p * a) a := by
  have m : most p ≤ 2 ^ 42 := by have := Nat.mul_le_mul hN hN; unfold most; omega
  have := Nat.mul_le_mul m ha
  exact ⟨hN, hr, hs, hT, inferInstance, inferInstance, coded_blind hu, he, he₀, counted_of enc mat Γ H E h, by omega, by omega, ht⟩
theorem fair_plays {enc₀ : Text p π.bare → Bytes} (hN : p.N ≤ 2 ^ 20) (hr : p.rows ≤ 2 ^ 24) (hs : π.slots ≤ 2 ^ 40) (hT : p.T ≤ 2 ^ 20)
    (ht : p.T ≤ π.seats) [Countable π.kem.EK] [Countable π.sig.PK]
    {Γ' : Suite} (hu : p.used = coded Γ') (he : enc.Injective) (he₀ : enc₀.Injective) (l : List (Move p π)) (out) (hl : l.length ≤ 2 ^ 200) :
    Fair p π enc enc₀ mat Γ H E (script l out) (most p * l.length) l.length := by
  simpa using fair_of enc mat Γ H E hN hr hs hT ht hu he he₀ (q := 0) (𝒜 := script l out) (fun _ => ⟨(plays_calls l).1.map, (plays_calls l).2.map⟩)
    (Nat.zero_le _) hl
end Gyre.Records.Typed.Witness
