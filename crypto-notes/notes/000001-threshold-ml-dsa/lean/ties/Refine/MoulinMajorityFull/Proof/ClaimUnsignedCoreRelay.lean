import Refine.MoulinMajorityFull.Proof.ClaimSourcedRelay
import Refine.MoulinMajorityFull.Proof.ClaimUnsignedCoreGate
open MoulinMajority MoulinMajority.Approvals
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Function Shared.Games Common
variable {G : Setup} {α β : Type}

def RNW : Call G ⊕ Empty → Prop | .inl (.inr r) => NoOnlineR r | _ => True

section
theorem rn_pure {x : β} : AsksOnly (RNW (G := G)) (pure x : Dn G β) := trivial
theorem rn_saying (w : OperatorCall G) : AsksOnly (RNW (G := G)) (saying w) := ⟨trivial, fun _ => trivial⟩
theorem rn_real {r : ByteMove G} (a : NoOnlineR r) : AsksOnly (RNW (G := G)) (real r) := ⟨a, fun _ => trivial⟩
theorem rn_hedge {ph : Bytes} {cm : ℕ} : AsksOnly (RNW (G := G)) (real (.hedge ph cm)) := rn_real (fun _ _ e => by cases e)
theorem rn_hashing (w : String) (parts : List Bytes) : AsksOnly (RNW (G := G)) (hashing w parts) :=
  asksOnly_map _ ⟨(fun _ _ e => by cases e), fun _ => trivial⟩
theorem rn_keyHashing (rho : Shared.Gauss.Key) (T : Vec 6 Fq) : AsksOnly (RNW (G := G)) (keyHashing rho T) :=
  asksOnly_bind _ _ (rn_real (fun _ _ e => by cases e)) fun _ =>
    asksOnly_bind _ _ (rn_hashing _ _) fun _ => rn_hashing _ _
theorem rn_certRead (d : Bytes) : AsksOnly (RNW (G := G)) (certRead d) := by
  unfold certRead
  split
  · split
    · exact asksOnly_map _ (rn_real (fun _ _ e => by cases e))
    · exact rn_pure
  · exact rn_pure
theorem rn_approvalRead (nm m : Bytes) : AsksOnly (RNW (G := G)) (approvalRead nm m) := asksOnly_map _ (rn_hashing _ _)
theorem rn_withdrawReads (p : Proc G) (m : Bytes) : AsksOnly (RNW (G := G)) (p.withdrawReads m) :=
  asksOnly_map _ (asksOnly_mapM _ fun _ => rn_approvalRead _ _)
theorem rn_fileIn (k : Kit G) (d : Bytes) : AsksOnly (RNW (G := G)) (fileIn k d) := by
  unfold fileIn
  split
  · exact asksOnly_map _ (rn_hashing _ _)
  · exact rn_pure
theorem rn_passing (p : Proc G) (f : Proc G → Dn G (Proc G)) (hf : AsksOnly (RNW (G := G)) (f p)) (r : Option Unit) :
    AsksOnly (RNW (G := G)) (passing p f r) := by
  unfold passing
  split
  · exact asksOnly_map _ hf
  · exact rn_pure
theorem rn_approveKey (h : Party G) (p : Proc G) : AsksOnly (RNW (G := G)) (p.approveKey h) := by
  refine asksOnly_bind _ _ (rn_saying _) fun r => ?_
  unfold passing
  split
  · exact asksOnly_map _ trivial
  · exact rn_pure
theorem rn_approve (k : Kit G) (h : Party G) (p : Proc G) (d c m : Bytes) : AsksOnly (RNW (G := G)) (p.approve k h d c m) := by
  refine asksOnly_bind _ _ (rn_fileIn k d) fun o => ?_
  rcases o with _ | ⟨a, b, x⟩
  · exact rn_pure
  · exact asksOnly_bind _ _ (rn_saying _) fun r => rn_passing p _ (asksOnly_bind _ _ (rn_approvalRead _ _) fun _ => rn_pure) r
theorem rn_vouch (h : Party G) (p : Proc G) (rb : Bytes) : AsksOnly (RNW (G := G)) (p.vouch h rb) := by
  unfold Proc.vouch
  split
  · split_ifs
    · exact asksOnly_bind _ _ (rn_saying _) fun r => rn_passing p _ (asksOnly_bind _ _ (rn_hashing _ _) fun _ =>
        asksOnly_bind _ _ (rn_approvalRead _ _) fun _ => rn_pure) r
    · exact rn_pure
  · exact rn_pure
theorem rn_reshare (k : Kit G) (h : Party G) (p : Proc G) (joins : Bool) (d new : Bytes) (n : ℕ) :
    AsksOnly (RNW (G := G)) (p.reshare k h joins d new n) := by
  refine asksOnly_bind _ _ (rn_fileIn k d) fun o => ?_
  rcases o with _ | ⟨old, y₀, x⟩
  · exact rn_pure
  · refine asksOnly_bind _ _ (asksOnly_ite (asksOnly_map _ (rn_keyHashing _ _)) rn_pure) fun _ => ?_
    show AsksOnly _ (if _ then _ else _)
    split_ifs
    all_goals first
      | exact rn_pure
      | exact asksOnly_bind _ _ (rn_saying _) fun r => by
          unfold passing
          split
          · exact asksOnly_map _ (asksOnly_map _ (rn_hashing _ _))
          · exact rn_pure
theorem rn_word (k : Kit G) (h : Party G) (p : Proc G) (f : Fault) (w : Public) :
    AsksOnly (RNW (G := G)) (p.word k h f w) := by
  cases w with
  | approveKey => simp only [Proc.word]; split_ifs; exacts [rn_pure, rn_approveKey h p]
  | approve d c m => exact asksOnly_bind _ _ (rn_certRead _) fun _ => by split_ifs; exacts [rn_approve k h p _ _ _, rn_pure]
  | vouch rb => simp only [Proc.word]; split_ifs; exacts [rn_vouch h p _, rn_pure]
  | withdraw c m =>
    simp only [Proc.word]; split_ifs
    exacts [asksOnly_bind _ _ (rn_withdrawReads p _) fun _ => asksOnly_map _ (rn_saying _), rn_pure]
  | withdrawVouch rb => exact asksOnly_bind _ _ (rn_hashing _ _) fun _ => asksOnly_bind _ _ (rn_withdrawReads p _) fun _ =>
                            asksOnly_bind _ _ (rn_saying _) fun _ => rn_pure
  | withdrawVouches => exact asksOnly_map _ (rn_saying _)
  | approveResharing d new n => exact asksOnly_bind _ _ (rn_certRead _) fun _ => rn_reshare k h p false _ _ _
  | approveJoining d new n => exact asksOnly_bind _ _ (rn_certRead _) fun _ => by split_ifs; exacts [rn_pure, rn_reshare k h p true _ _ _]
  | _ => exact rn_pure
end

theorem rn_start {flt : Fault} (s : St G) (h : Party G) (p : Proc G) (c : ℕ) (new : Bool) (d : Bytes) :
    AsksOnly (RNW (G := G)) (s.start h p flt c new d) := by
  unfold St.start
  split
  · split_ifs
    all_goals first
      | exact rn_pure
      | (refine asksOnly_bind _ _ rn_hedge fun _ => ?_
         refine asksOnly_bind _ _ (rn_real (fun _ _ e => by cases e)) fun y => ?_
         cases y <;> exact rn_pure)
  · exact rn_pure
theorem rn_digest (r : RunOf G) (common : Bytes) : AsksOnly (RNW (G := G)) (r.digest common) := by
  unfold RunOf.digest
  dsimp only
  split_ifs
  all_goals first
    | exact asksOnly_bind _ _ (rn_hashing _ _) fun _ => asksOnly_bind _ _ (rn_hashing _ _) fun _ => rn_pure
    | exact asksOnly_bind _ _ rn_pure fun _ => asksOnly_bind _ _ (rn_hashing _ _) fun _ => rn_pure
theorem rn_step (s : St G) (h : Party G) (p : Proc G) (f : Fault) (c : ℕ) (b : Handle) (common private' : Bytes) (φ : ℕ) :
    AsksOnly (RNW (G := G)) (s.step h p f c b common private' φ) := by
  unfold St.step
  split
  · exact rn_pure
  · split_ifs
    all_goals first
      | exact rn_pure
      | (dsimp only
         refine asksOnly_bind _ _ rn_hedge fun _ => ?_
         refine asksOnly_bind _ _ (rn_real (fun _ _ e => by cases e)) fun y => ?_
         refine asksOnly_bind _ _ ?_ fun r' => ?_
         · first | exact rn_pure | exact asksOnly_map _ (rn_digest _ _)
         · refine asksOnly_bind _ _ ?_ fun _ => rn_pure
           first | exact rn_keyHashing _ _ | exact rn_pure)
theorem rn_show (s : St G) (h : Party G) (p : Proc G) (b : Handle) :
    AsksOnly (RNW (G := G)) (s.disclose h p b) := by
  unfold St.disclose
  split
  · exact rn_pure
  · exact asksOnly_map _ (rn_real (fun _ _ e => by cases e))
theorem rn_ask (k : Kit G) (N : ℕ) (s : St G) (h : Party G) (x : Public) (f : Fault) (c : ℕ) (p0 : Proc G)
    (hp : s.procs h = some p0) (hx : ∀ b o, x ≠ .openSigning b o) : AsksOnly (RNW (G := G)) (s.ask k N h x f c) := by
  unfold St.ask
  rw [hp]
  dsimp only
  split_ifs
  · cases x with
    | start d => exact asksOnly_map _ (rn_start (s.put h { p0 with calls := p0.calls + 1 }) h { p0 with calls := p0.calls + 1 } c false d)
    | join d => exact asksOnly_map _ (rn_start (s.put h { p0 with calls := p0.calls + 1 }) h { p0 with calls := p0.calls + 1 } c true d)
    | openSigning b o => exact absurd rfl (hx b o)
    | step b cm pr φ => exact rn_step (s.put h { p0 with calls := p0.calls + 1 }) h { p0 with calls := p0.calls + 1 } f c b cm pr φ
    | disclose b => exact rn_show _ h _ b
    | abort b => exact rn_pure
    | _ =>
      dsimp only
      split_ifs
      all_goals first
        | exact asksOnly_map _ (rn_word k h _ f _)
        | exact asksOnly_map _ rn_pure
        | exact asksOnly_map _ (rn_certRead _)
  · exact rn_pure

theorem relay_nw (k : Kit G) (N : ℕ) (fin : α → St G → Dn G β) (x : Move G) (hx : ∀ h b o f c, x ≠ .ask h (.openSigning b o) f c)
    (s : St G) : AsksOnly (RNW (G := G)) ((relayPlain k N fin).layer.host x s) := by
  cases x with
  | ora z => exact asksOnly_map _ (rn_real (fun _ _ e => by cases e))
  | fn f => exact asksOnly_map _ (rn_real (fun _ _ e => by cases e))
  | committee ρ data =>
    refine asksOnly_bind _ _ (rn_real (r := .committee ρ data) (fun _ _ e => by cases e)) fun y => ?_
    cases y
    · exact trivial
    · exact asksOnly_map _ (rn_hashing _ _)
  | spawn h roster hedge c a =>
    exact asksOnly_ite (asksOnly_map _ (rn_saying (.restart h))) trivial
  | ask h y f c =>
    show AsksOnly _ (s.ask k N h y f c)
    cases hp : s.procs h with
    | none => unfold St.ask; rw [hp]; trivial
    | some p => exact rn_ask k N s h y f c p hp fun b o e => hx h b o f c (by rw [e])
end Refine.MoulinMajorityFull
