import Refine.MoulinMajorityFull.Proof.ClaimPopsBase
import Refine.MoulinMajorityFull.Proof.ClaimPopsDefs
import Refine.MoulinMajorityFull.Proof.ClaimSourcedRelay
open MoulinMajority MoulinMajority.Approvals
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Function Shared.Games Common
open Common.Hop (calls_add)
variable {G : Setup} {α β γ : Type}

def srMark : Call G ⊕ Empty → Bool
  | .inl (.inr (.start ..)) => true
  | .inl (.inr (.reply ..)) => true
  | _ => false

section
theorem sc_zero {p : Dn G β} {f : β → Dn G γ} (h : Law.Calls srMark p 0) (h' : ∀ a, Law.Calls srMark (f a) 0) :
    Law.Calls srMark (p >>= f) 0 := Law.calls_mono (calls_add h h') (by omega)
theorem sc_pure {x : β} : Law.Calls srMark (pure x : Dn G β) 0 := trivial
theorem sc_saying (w : OperatorCall G) : Law.Calls srMark (saying w) 0 := ⟨by simp [srMark], fun _ => trivial⟩
theorem sc_real0 (r : ByteMove G) (h : srMark (.inl (.inr r)) = false) : Law.Calls srMark (real r) 0 :=
  ⟨by simp [h], fun _ => trivial⟩
theorem sc_real1 (r : ByteMove G) : Law.Calls srMark (real r) 1 := ⟨Bool.toNat_le _, fun _ => trivial⟩
theorem sc_hashing (w : String) (parts : List Bytes) : Law.Calls srMark (hashing (G := G) w parts) 0 :=
  Law.calls_map.2 (sc_real0 _ rfl)
theorem sc_mapM {ι γ : Type} {f : ι → Dn G γ} (L : List ι) (h : ∀ i, Law.Calls srMark (f i) 0) :
    Law.Calls srMark (L.mapM f) 0 := by
  induction L with
  | nil => trivial
  | cons i L ih => rw [List.mapM_cons]; exact sc_zero (h i) fun _ => sc_zero ih fun _ => trivial
theorem sc_keyHashing (rho : Shared.Gauss.Key) (T : Vec 6 Fq) : Law.Calls srMark (keyHashing (G := G) rho T) 0 := by
  unfold keyHashing
  exact sc_zero (sc_real0 _ rfl) fun _ => sc_zero (sc_hashing _ _) fun _ => sc_hashing _ _
theorem sc_certRead (d : Bytes) : Law.Calls srMark (certRead (G := G) d) 0 := by
  unfold certRead
  split
  · split
    · exact Law.calls_map.2 (sc_real0 _ rfl)
    · exact sc_pure
  · exact sc_pure
theorem sc_approvalRead (nm m : Bytes) : Law.Calls srMark (approvalRead (G := G) nm m) 0 := Law.calls_map.2 (sc_hashing _ _)
theorem sc_withdrawReads (p : Proc G) (m : Bytes) : Law.Calls srMark (p.withdrawReads m) 0 :=
  Law.calls_map.2 (sc_mapM _ fun _ => sc_approvalRead _ _)
theorem sc_fileIn (k : Kit G) (d : Bytes) : Law.Calls srMark (fileIn k d) 0 := by
  unfold fileIn
  split
  · exact Law.calls_map.2 (sc_hashing _ _)
  · exact sc_pure
theorem sc_passing (p : Proc G) (f : Proc G → Dn G (Proc G)) (hf : Law.Calls srMark (f p) 0) (r : Option Unit) :
    Law.Calls srMark (passing p f r) 0 := by
  unfold passing
  split
  · exact Law.calls_map.2 hf
  · exact sc_pure
theorem sc_approveKey (h : Party G) (p : Proc G) : Law.Calls srMark (p.approveKey h) 0 := by
  refine sc_zero (sc_saying _) fun r => ?_
  unfold passing
  split
  · exact Law.calls_map.2 trivial
  · exact sc_pure
theorem sc_approve (k : Kit G) (h : Party G) (p : Proc G) (d c m : Bytes) : Law.Calls srMark (p.approve k h d c m) 0 := by
  refine sc_zero (sc_fileIn k d) fun o => ?_
  rcases o with _ | ⟨a, b, x⟩
  · exact sc_pure
  · exact sc_zero (sc_saying _) fun r => sc_passing p _ (sc_zero (sc_approvalRead _ _) fun _ => sc_pure) r
theorem sc_vouch (h : Party G) (p : Proc G) (rb : Bytes) : Law.Calls srMark (p.vouch h rb) 0 := by
  unfold Proc.vouch
  split
  · split_ifs
    · exact sc_zero (sc_saying _) fun r => sc_passing p _ (sc_zero (sc_hashing _ _) fun _ =>
        sc_zero (sc_approvalRead _ _) fun _ => sc_pure) r
    · exact sc_pure
  · exact sc_pure
theorem sc_reshare (k : Kit G) (h : Party G) (p : Proc G) (joins : Bool) (d new : Bytes) (n : ℕ) :
    Law.Calls srMark (p.reshare k h joins d new n) 0 := by
  refine sc_zero (sc_fileIn k d) fun o => ?_
  rcases o with _ | ⟨old, y₀, x⟩
  · exact sc_pure
  · refine sc_zero (by split_ifs <;> first | exact Law.calls_map.2 (sc_keyHashing _ _) | exact sc_pure) fun _ => ?_
    show Law.Calls _ (if _ then _ else _) 0
    split_ifs
    all_goals first
      | exact sc_pure
      | exact sc_zero (sc_saying _) fun r => by
          unfold passing
          split
          · exact Law.calls_map.2 (Law.calls_map.2 (sc_hashing _ _))
          · exact sc_pure
theorem sc_word (k : Kit G) (h : Party G) (p : Proc G) (f : Fault) (w : Public) : Law.Calls srMark (p.word k h f w) 0 := by
  cases w with
  | approveKey => simp only [Proc.word]; split_ifs; exacts [sc_pure, sc_approveKey h p]
  | approve d c m => exact sc_zero (sc_certRead _) fun _ => by split_ifs; exacts [sc_approve k h p _ _ _, sc_pure]
  | vouch rb => simp only [Proc.word]; split_ifs; exacts [sc_vouch h p _, sc_pure]
  | withdraw c m =>
    simp only [Proc.word]; split_ifs
    exacts [sc_zero (sc_withdrawReads p _) fun _ => Law.calls_map.2 (sc_saying _), sc_pure]
  | withdrawVouch rb =>
    simp only [Proc.word]
    exact sc_zero (sc_hashing _ _) fun _ => sc_zero (sc_withdrawReads p _) fun _ => sc_zero (sc_saying _) fun _ => sc_pure
  | withdrawVouches => exact Law.calls_map.2 (sc_saying _)
  | approveResharing d new n => exact sc_zero (sc_certRead _) fun _ => sc_reshare k h p false _ _ _
  | approveJoining d new n => exact sc_zero (sc_certRead _) fun _ => by split_ifs; exacts [sc_pure, sc_reshare k h p true _ _ _]
  | _ => exact sc_pure
end

theorem sc_start {flt : Fault} (s : St G) (h : Party G) (p : Proc G) (c : ℕ) (new : Bool) (d : Bytes) :
    Law.Calls srMark (s.start h p flt c new d) 1 := by
  unfold St.start
  split
  · split_ifs
    all_goals first
      | exact trivial
      | exact Law.calls_mono (calls_add (sc_real0 _ rfl) fun _ => calls_add (sc_real1 _) fun y => by
          cases y <;> exact sc_pure) (by omega)
  · exact trivial
theorem sc_online (s : St G) (h : Party G) (p : Proc G) (c : ℕ) (b : Handle) (o : Bytes) :
    Law.Calls srMark (s.sign h p c b o) 0 := by
  unfold St.sign
  split
  · refine sc_zero (sc_approvalRead _ _) fun _ => ?_
    split_ifs
    all_goals first
      | exact sc_pure
      | exact sc_zero (sc_real0 _ rfl) fun _ => sc_zero (sc_real0 _ rfl) fun y => by cases y <;> exact sc_pure
  · exact sc_pure
theorem sc_digest (r : RunOf G) (common : Bytes) : Law.Calls srMark (r.digest common) 0 := by
  unfold RunOf.digest
  dsimp only
  split_ifs
  all_goals first
    | exact sc_zero (sc_hashing _ _) fun _ => sc_zero (sc_hashing _ _) fun _ => sc_pure
    | exact sc_zero sc_pure fun _ => sc_zero (sc_hashing _ _) fun _ => sc_pure
theorem sc_step (s : St G) (h : Party G) (p : Proc G) (f : Fault) (c : ℕ) (b : Handle) (common private' : Bytes) (φ : ℕ) :
    Law.Calls srMark (s.step h p f c b common private' φ) 1 := by
  unfold St.step
  split
  · exact trivial
  · split_ifs
    all_goals first
      | exact trivial
      | (dsimp only
         refine Law.calls_mono (calls_add (sc_real0 _ rfl) fun _ => calls_add (sc_real1 _) fun y =>
           calls_add (m := 0) (n := 0) ?_ fun r' => sc_zero ?_ fun _ => sc_pure) (by omega)
         · first | exact sc_pure | exact Law.calls_map.2 (sc_digest _ _)
         · first | exact sc_keyHashing _ _ | exact sc_pure)
theorem sc_show (s : St G) (h : Party G) (p : Proc G) (b : Handle) : Law.Calls srMark (s.disclose h p b) 0 := by
  unfold St.disclose
  split
  · exact sc_pure
  · exact Law.calls_map.2 (sc_real0 _ rfl)
theorem sc_ask (k : Kit G) (N : ℕ) (s : St G) (h : Party G) (x : Public) (f : Fault) (c : ℕ) :
    Law.Calls srMark (s.ask k N h x f c) 1 := by
  unfold St.ask
  cases hp : s.procs h with
  | none => exact trivial
  | some p0 =>
    dsimp only
    split_ifs
    · cases x with
      | start d => exact Law.calls_map.2 (sc_start _ h _ c false d)
      | join d => exact Law.calls_map.2 (sc_start _ h _ c true d)
      | openSigning b o => exact Law.calls_mono (sc_online _ h _ c b o) (by omega)
      | step b cm pr φ => exact sc_step _ h _ f c b cm pr φ
      | disclose b => exact Law.calls_mono (sc_show _ h _ b) (by omega)
      | abort b => exact trivial
      | _ =>
        dsimp only
        split_ifs
        all_goals first
          | exact Law.calls_mono (Law.calls_map.2 (sc_word k h _ f _)) (by omega)
          | exact trivial
          | exact Law.calls_mono (Law.calls_map.2 (sc_certRead _)) (by omega)
    · exact trivial
theorem calls_ite {Q : Type} {R : Q → Type} {δ : Type} {c : Q → Bool} {b : Prop} [Decidable b] {p q : Prog Q R δ} {n : ℕ}
    (hp : Law.Calls c p n) (hq : Law.Calls c q n) : Law.Calls c (if b then p else q) n := by
  split_ifs <;> assumption
theorem relay_count (k : Kit G) (N : ℕ) (fin : α → St G → Dn G β) (x : Move G) (hx : x.isOra = false) (s : St G) :
    Law.Calls srMark ((relayPlain k N fin).layer.host x s) 1 := by
  cases x with
  | ora z => cases hx
  | fn f => cases hx
  | committee ρ data =>
    refine Law.calls_mono (calls_add (m := 0) (sc_real0 _ rfl) fun y => ?_) (by omega)
    cases y
    · exact trivial
    · exact Law.calls_map.2 (Law.calls_map.2 (sc_real0 _ rfl))
  | spawn h roster hedge c a =>
    exact calls_ite (Law.calls_mono (n := 0) (Law.calls_map.2 (sc_saying _)) (by omega)) trivial
  | ask h y f c => exact sc_ask k N s h y f c

theorem wspends_of_calls_mul {Q : Type} {R : Q → Type} {δ : Type} {w : Q → ℕ} {c : Q → Bool} (m : ℕ)
    (hw : ∀ q, w q ≤ m * (c q).toNat) {p : Prog Q R δ} {n : ℕ} (h : Law.Calls c p n) :
    WSpends w p (m * n) fun _ _ => True := by
  induction p generalizing n with
  | ret a => trivial
  | draw d k ih => exact fun x hx => ih x (h x hx)
  | ask q k ih =>
    refine ⟨(hw q).trans (Nat.mul_le_mul_left m h.1), fun r => ?_⟩
    have := ih r (h.2 r)
    have e : m * n - w q = m * (n - (c q).toNat) + (m * (c q).toNat - w q) := by
      have h1 := h.1; have h2 := hw q
      rw [Nat.mul_sub]; have : m * (c q).toNat ≤ m * n := Nat.mul_le_mul_left m h1
      omega
    rw [e]
    exact WSpends.imp (WSpends.add this _) fun _ _ _ => trivial
theorem relay_src_w (k : Kit G) (N : ℕ) (fin : α → St G → Dn G β) (x : Move G) (hx : x.isOra = false) (t : St G) :
    WSpends (Sum.elim dutySrc fun _ => 0) ((relayPlain k N fin).layer.host x t) 3 fun _ _ => True := by
  have h := wspends_of_calls_mul (w := Sum.elim dutySrc fun _ => 0) 2 (fun q => by
      rcases q with (w | r) | e
      · simp [dutySrc]
      · cases r <;> simp [dutySrc, realSrc, srMark]
      · exact e.elim) (relay_count k N fin x hx t)
  exact WSpends.imp (WSpends.add h 1) fun _ _ _ => trivial
theorem relay_src (k : Kit G) (N : ℕ) (fin : α → St G → Dn G β) (x : Move G) (hx : x.isOra = false) (t : St G) :
    AsksOnly (Sum.elim DutyNoSrc fun _ => True) ((relayPlain k N fin).layer.host x t) ∧
      WSpends (Sum.elim dutySrc fun _ => 0) ((relayPlain k N fin).layer.host x t) 3 fun _ _ => True := by
  refine ⟨?_, relay_src_w k N fin x hx t⟩
  let H : List (Bytes × ℕ) := match x with | .ask h _ _ c => (t.procs h).elim [] fun p => (List.range 4).map fun i => (p.hedge, c + i) | _ => []
  have hH : ∀ h y f c p, x = .ask h y f c → t.procs h = some p → ∀ i < 4, (p.hedge, c + i) ∈ H := by
    intro h y f c p e hp i hi; subst e
    simp only [H, hp, Option.elim]
    exact List.mem_map.2 ⟨i, List.mem_range.2 hi, rfl⟩
  refine asksOnly_mono (relay_ok k N fin x hx t H hH) fun y hy => ?_
  rcases y with (w | r) | e
  · trivial
  · exact hy.1
  · exact e.elim
end Refine.MoulinMajorityFull
