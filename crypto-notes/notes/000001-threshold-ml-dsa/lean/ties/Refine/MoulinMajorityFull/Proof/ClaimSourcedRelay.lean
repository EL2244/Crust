import Refine.MoulinMajorityFull.Proof.ClaimSourcedGate
open MoulinMajority MoulinMajority.Approvals
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Function Shared.Games Common
variable {G : Setup} {α β : Type}

def RelOk (ph : Bytes) (cm : ℕ) : Call G ⊕ Empty → Prop
  | .inl (.inr r) => (∀ f, r = .fn f → isSource (.inr f) = false) ∧ ∀ a b, r = .hedge a b → a = ph ∧ ∃ i < 4, b = cm + i
  | _ => True

section
variable {ph : Bytes} {cm : ℕ}
theorem asksOnly_mapM {Q : Type} {R : Q → Type} {ι γ : Type} {ok : Q → Prop} {f : ι → Prog Q R γ} (L : List ι)
    (h : ∀ i, AsksOnly ok (f i)) : AsksOnly ok (L.mapM f) := by
  induction L with
  | nil => trivial
  | cons i L ih => rw [List.mapM_cons]; exact asksOnly_bind _ _ (h i) fun _ => asksOnly_bind _ _ ih fun _ => trivial
theorem asksOnly_ite {Q : Type} {R : Q → Type} {γ : Type} {ok : Q → Prop} {c : Prop} [i : Decidable c] {p q : Prog Q R γ}
    (hp : AsksOnly ok p) (hq : AsksOnly ok q) : AsksOnly ok (if c then p else q) := by
  cases i <;> assumption
theorem ro_pure {x : β} : AsksOnly (RelOk (G := G) ph cm) (pure x : Dn G β) := trivial
theorem ro_saying (w : OperatorCall G) : AsksOnly (RelOk (G := G) ph cm) (saying w) := ⟨trivial, fun _ => trivial⟩
theorem ro_real {r : ByteMove G} (a : ∀ f, r ≠ .fn f) (b : ∀ y n, r ≠ .hedge y n) : AsksOnly (RelOk (G := G) ph cm) (real r) :=
  ⟨⟨fun f e => (a f e).elim, fun y n e => (b y n e).elim⟩, fun _ => trivial⟩
theorem ro_hedge : AsksOnly (RelOk (G := G) ph cm) (real (.hedge ph cm)) :=
  ⟨⟨fun f e => (by cases e), fun a b e => (by cases e; exact ⟨rfl, 0, by decide, rfl⟩)⟩, fun _ => trivial⟩
theorem ro_hedge_up (pu : ℕ) : AsksOnly (RelOk (G := G) ph cm) (real (.hedge ph (upTo pu cm))) :=
  ⟨⟨fun f e => (by cases e), fun a b e => (by cases e; exact ⟨rfl, _, Nat.mod_lt _ (by decide), rfl⟩)⟩, fun _ => trivial⟩
theorem ro_hashing (w : String) (parts : List Bytes) : AsksOnly (RelOk (G := G) ph cm) (hashing w parts) :=
  asksOnly_map _ ⟨⟨fun f e => (by cases e; rfl), fun a b e => (by cases e)⟩, fun _ => trivial⟩
theorem ro_keyHashing (rho : Shared.Gauss.Key) (T : Vec 6 Fq) : AsksOnly (RelOk (G := G) ph cm) (keyHashing rho T) :=
  asksOnly_bind _ _ (ro_real (fun _ e => by cases e) fun _ _ e => by cases e) fun _ =>
    asksOnly_bind _ _ (ro_hashing _ _) fun _ => ro_hashing _ _
theorem ro_certRead (d : Bytes) : AsksOnly (RelOk (G := G) ph cm) (certRead d) := by
  unfold certRead
  split
  · split
    · exact asksOnly_map _ (ro_real (fun _ e => by cases e) fun _ _ e => by cases e)
    · exact ro_pure
  · exact ro_pure
theorem ro_approvalRead (nm m : Bytes) : AsksOnly (RelOk (G := G) ph cm) (approvalRead nm m) := asksOnly_map _ (ro_hashing _ _)
theorem ro_withdrawReads (p : Proc G) (m : Bytes) : AsksOnly (RelOk (G := G) ph cm) (p.withdrawReads m) :=
  asksOnly_map _ (asksOnly_mapM _ fun _ => ro_approvalRead _ _)
theorem ro_fileIn (k : Kit G) (d : Bytes) : AsksOnly (RelOk (G := G) ph cm) (fileIn k d) := by
  unfold fileIn
  split
  · exact asksOnly_map _ (ro_hashing _ _)
  · exact ro_pure
theorem ro_passing (p : Proc G) (f : Proc G → Dn G (Proc G)) (hf : AsksOnly (RelOk (G := G) ph cm) (f p)) (r : Option Unit) :
    AsksOnly (RelOk (G := G) ph cm) (passing p f r) := by
  unfold passing
  split
  · exact asksOnly_map _ hf
  · exact ro_pure
theorem ro_approveKey (h : Party G) (p : Proc G) : AsksOnly (RelOk (G := G) ph cm) (p.approveKey h) := by
  refine asksOnly_bind _ _ (ro_saying _) fun r => ?_
  unfold passing
  split
  · exact asksOnly_map _ trivial
  · exact ro_pure
theorem ro_approve (k : Kit G) (h : Party G) (p : Proc G) (d c m : Bytes) : AsksOnly (RelOk (G := G) ph cm) (p.approve k h d c m) := by
  refine asksOnly_bind _ _ (ro_fileIn k d) fun o => ?_
  rcases o with _ | ⟨a, b, x⟩
  · exact ro_pure
  · exact asksOnly_bind _ _ (ro_saying _) fun r => ro_passing p _ (asksOnly_bind _ _ (ro_approvalRead _ _) fun _ => ro_pure) r
theorem ro_vouch (h : Party G) (p : Proc G) (rb : Bytes) : AsksOnly (RelOk (G := G) ph cm) (p.vouch h rb) := by
  unfold Proc.vouch
  split
  · split_ifs
    · exact asksOnly_bind _ _ (ro_saying _) fun r => ro_passing p _ (asksOnly_bind _ _ (ro_hashing _ _) fun _ =>
        asksOnly_bind _ _ (ro_approvalRead _ _) fun _ => ro_pure) r
    · exact ro_pure
  · exact ro_pure
theorem ro_reshare (k : Kit G) (h : Party G) (p : Proc G) (joins : Bool) (d new : Bytes) (n : ℕ) :
    AsksOnly (RelOk (G := G) ph cm) (p.reshare k h joins d new n) := by
  refine asksOnly_bind _ _ (ro_fileIn k d) fun o => ?_
  rcases o with _ | ⟨old, y₀, x⟩
  · exact ro_pure
  · refine asksOnly_bind _ _ (asksOnly_ite (asksOnly_map _ (ro_keyHashing _ _)) ro_pure) fun _ => ?_
    show AsksOnly _ (if _ then _ else _)
    split_ifs
    all_goals first
      | exact ro_pure
      | exact asksOnly_bind _ _ (ro_saying _) fun r => by
          unfold passing
          split
          · exact asksOnly_map _ (asksOnly_map _ (ro_hashing _ _))
          · exact ro_pure
theorem ro_word (k : Kit G) (h : Party G) (p : Proc G) (f : Fault) (w : Public) :
    AsksOnly (RelOk (G := G) ph cm) (p.word k h f w) := by
  cases w with
  | approveKey => simp only [Proc.word]; split_ifs; exacts [ro_pure, ro_approveKey h p]
  | approve d c m => exact asksOnly_bind _ _ (ro_certRead _) fun _ => by split_ifs; exacts [ro_approve k h p _ _ _, ro_pure]
  | vouch rb => simp only [Proc.word]; split_ifs; exacts [ro_vouch h p _, ro_pure]
  | withdraw c m =>
    simp only [Proc.word]; split_ifs
    exacts [asksOnly_bind _ _ (ro_withdrawReads p _) fun _ => asksOnly_map _ (ro_saying _), ro_pure]
  | withdrawVouch rb => exact asksOnly_bind _ _ (ro_hashing _ _) fun _ => asksOnly_bind _ _ (ro_withdrawReads p _) fun _ =>
                            asksOnly_bind _ _ (ro_saying _) fun _ => ro_pure
  | withdrawVouches => exact asksOnly_map _ (ro_saying _)
  | approveResharing d new n => exact asksOnly_bind _ _ (ro_certRead _) fun _ => ro_reshare k h p false _ _ _
  | approveJoining d new n => exact asksOnly_bind _ _ (ro_certRead _) fun _ => by split_ifs; exacts [ro_pure, ro_reshare k h p true _ _ _]
  | _ => exact ro_pure
end

theorem ro_start {flt : Fault} (s : St G) (h : Party G) (p : Proc G) (c : ℕ) (new : Bool) (d : Bytes) :
    AsksOnly (RelOk (G := G) p.hedge c) (s.start h p flt c new d) := by
  unfold St.start
  split
  · split_ifs
    all_goals first
      | exact ro_pure
      | (refine asksOnly_bind _ _ (ro_hedge_up _) fun _ => ?_
         refine asksOnly_bind _ _ (ro_real (fun _ e => by cases e) fun _ _ e => by cases e) fun y => ?_
         cases y <;> exact ro_pure)
  · exact ro_pure
theorem ro_online (s : St G) (h : Party G) (p : Proc G) (c : ℕ) (b : Handle) (o : Bytes) :
    AsksOnly (RelOk (G := G) p.hedge c) (s.sign h p c b o) := by
  unfold St.sign
  split
  · refine asksOnly_bind _ _ (ro_approvalRead _ _) fun _ => ?_
    split_ifs
    all_goals first
      | exact ro_pure
      | (refine asksOnly_bind _ _ ro_hedge fun _ => ?_
         refine asksOnly_bind _ _ (ro_real (fun _ e => by cases e) fun _ _ e => by cases e) fun y => ?_
         cases y <;> exact ro_pure)
  · exact ro_pure
theorem ro_digest {ph : Bytes} {cm : ℕ} (r : RunOf G) (common : Bytes) : AsksOnly (RelOk (G := G) ph cm) (r.digest common) := by
  unfold RunOf.digest
  dsimp only
  split_ifs
  all_goals first
    | exact asksOnly_bind _ _ (ro_hashing _ _) fun _ => asksOnly_bind _ _ (ro_hashing _ _) fun _ => ro_pure
    | exact asksOnly_bind _ _ ro_pure fun _ => asksOnly_bind _ _ (ro_hashing _ _) fun _ => ro_pure
theorem ro_step (s : St G) (h : Party G) (p : Proc G) (f : Fault) (c : ℕ) (b : Handle) (common private' : Bytes) (φ : ℕ) :
    AsksOnly (RelOk (G := G) p.hedge c) (s.step h p f c b common private' φ) := by
  unfold St.step
  split
  · exact ro_pure
  · split_ifs
    all_goals first
      | exact ro_pure
      | (dsimp only
         refine asksOnly_bind _ _ (ro_hedge_up _) fun _ => ?_
         refine asksOnly_bind _ _ (ro_real (fun _ e => by cases e) fun _ _ e => by cases e) fun y => ?_
         refine asksOnly_bind _ _ ?_ fun r' => ?_
         · first | exact ro_pure | exact asksOnly_map _ (ro_digest _ _)
         · refine asksOnly_bind _ _ ?_ fun _ => ro_pure
           first | exact ro_keyHashing _ _ | exact ro_pure)
theorem ro_show {ph : Bytes} {cm : ℕ} (s : St G) (h : Party G) (p : Proc G) (b : Handle) :
    AsksOnly (RelOk (G := G) ph cm) (s.disclose h p b) := by
  unfold St.disclose
  split
  · exact ro_pure
  · exact asksOnly_map _ (ro_real (fun _ e => by cases e) fun _ _ e => by cases e)
theorem ro_ask (k : Kit G) (N : ℕ) (s : St G) (h : Party G) (x : Public) (f : Fault) (c : ℕ) (p0 : Proc G)
    (hp : s.procs h = some p0) : AsksOnly (RelOk (G := G) p0.hedge c) (s.ask k N h x f c) := by
  unfold St.ask
  rw [hp]
  dsimp only
  split_ifs
  · cases x with
    | start d => exact asksOnly_map _ (ro_start (s.put h { p0 with calls := p0.calls + 1 }) h { p0 with calls := p0.calls + 1 } c false d)
    | join d => exact asksOnly_map _ (ro_start (s.put h { p0 with calls := p0.calls + 1 }) h { p0 with calls := p0.calls + 1 } c true d)
    | openSigning b o => exact ro_online (s.put h { p0 with calls := p0.calls + 1 }) h { p0 with calls := p0.calls + 1 } c b o
    | step b cm pr φ => exact ro_step (s.put h { p0 with calls := p0.calls + 1 }) h { p0 with calls := p0.calls + 1 } f c b cm pr φ
    | disclose b => exact ro_show _ h _ b
    | abort b => exact ro_pure
    | _ =>
      dsimp only
      split_ifs
      all_goals first
        | exact asksOnly_map _ (ro_word k h _ f _)
        | exact asksOnly_map _ ro_pure
        | exact asksOnly_map _ (ro_certRead _)
  · exact ro_pure
theorem dutyOk_of_rel {ph : Bytes} {cm : ℕ} {H : List (Bytes × ℕ)} (hH : ∀ i < 4, (ph, cm + i) ∈ H) :
    ∀ y : Call G ⊕ Empty, RelOk ph cm y → Sum.elim (DutyOk H) (fun _ => True) y
  | .inl (.inl _), _ => trivial
  | .inl (.inr r), h => ⟨h.1, fun a b e => by obtain ⟨e1, i, hi, e2⟩ := h.2 a b e; rw [e1, e2]; exact hH i hi⟩
  | .inr e, _ => e.elim
theorem relay_ok (k : Kit G) (N : ℕ) (fin : α → St G → Dn G β) (x : Move G) (hx : x.isOra = false) (s : St G)
    (H : List (Bytes × ℕ)) (hH : ∀ h y f c p, x = .ask h y f c → s.procs h = some p → ∀ i < 4, (p.hedge, c + i) ∈ H) :
    AsksOnly (Sum.elim (DutyOk H) fun _ => True) ((relayPlain k N fin).layer.host x s) := by
  cases x with
  | ora z => cases hx
  | fn f => cases hx
  | committee ρ data =>
    refine asksOnly_bind _ _ (show AsksOnly _ (real (G := G) (.committee ρ data)) from
      ⟨realOk_plain (fun _ e => (by cases e)) (fun _ _ e => (by cases e)), fun _ => trivial⟩) fun y => ?_
    cases y
    · exact trivial
    · exact asksOnly_map _ (asksOnly_map _ (show AsksOnly _ (real (G := G) (.fn (.hash _))) from
        ⟨⟨fun f e => (by cases e; rfl), fun _ _ e => (by cases e)⟩, fun _ => trivial⟩))
  | spawn h roster hedge c a =>
    exact asksOnly_ite (asksOnly_map _ (show AsksOnly (Sum.elim (DutyOk H) fun _ => True) (saying (G := G) (.restart h)) from
        ⟨trivial, fun _ => trivial⟩)) trivial
  | ask h y f c =>
    show AsksOnly _ (s.ask k N h y f c)
    cases hp : s.procs h with
    | none => unfold St.ask; rw [hp]; trivial
    | some p => exact asksOnly_mono (ro_ask k N s h y f c p hp) (dutyOk_of_rel (hH h y f c p rfl hp))
end Refine.MoulinMajorityFull
