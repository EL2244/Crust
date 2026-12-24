import Refine.MoulinMajorityFull.Proof.ClaimKeepsReplyRelay
import Refine.MoulinMajorityFull.Proof.ClaimKeepsWordBase
import MoulinMajority.Proof.GatePassBase
open Moulin.Proof.Box MoulinMajority MoulinMajority.Approvals MoulinMajority.ByteBlame
open MoulinMajority.ByteBlame.Road.Gate
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Function Shared.Games Common
open MoulinMajority.ByteBlame.Road.Gate (Only Inner)
variable {G : Setup} {α β γ : Type}

theorem lower_inner (k : Kit G) (last : LayerOutput G β → State G → Moulin.Proof.Box.X Bool) (X : Tables) {x : ByteMove G}
    (hx : Road.Gate.Inner x) {b : Lower k last × List Point} {y : x.Reply} {b' : Lower k last × List Point}
    (h : LowerAct k last X x b y b') : RealAct X x () y () ∧ b'.1 = b.1 := by
  obtain ⟨b0, l0⟩ := b; obtain ⟨b1, l1⟩ := b'
  rcases hx with ⟨o, rfl⟩ | ⟨w, p, rfl⟩
  · obtain ⟨e1, e2, -⟩ := lowerAct_ora h; exact ⟨e1, e2⟩
  · obtain ⟨e1, e2, -⟩ := lowerAct_fn h; exact ⟨e1, e2⟩

theorem only_mono {P Q : γ → Prop} {p : Prog (ByteMove G) ByteMove.Reply γ} (h : Only P p) (u : ∀ b, P b → Q b) : Only Q p := by
  induction p with
  | ret a => exact u a h
  | draw q f ih => exact fun a => ih a (h a)
  | ask x f ih => exact ⟨h.1, fun y => ih y (h.2 y)⟩

theorem path_lower_only (k : Kit G) (last : LayerOutput G β → State G → Moulin.Proof.Box.X Bool) (X : Tables) {P : γ → Prop}
    {p : Prog (ByteMove G) ByteMove.Reply γ} (hp : Only P p) {b : Lower k last × List Point} {r : γ} {b' : Lower k last × List Point}
    (u : Approvals.Path (LowerAct k last X) p b r b') : Approvals.Path (RealAct X) p () r () ∧ b'.1 = b.1 := by
  induction p generalizing b with
  | ret a => obtain ⟨rfl, rfl⟩ := u; exact ⟨⟨rfl, rfl⟩, rfl⟩
  | draw q f ih => obtain ⟨a, u⟩ := u; obtain ⟨v, e⟩ := ih a (hp a) u; exact ⟨⟨a, v⟩, e⟩
  | ask x f ih =>
    obtain ⟨y, b₁, m, u⟩ := u
    obtain ⟨m', e₁⟩ := lower_inner k last X hp.1 m
    obtain ⟨v, e₂⟩ := ih y (hp.2 y) u
    exact ⟨⟨y, (), m', v⟩, e₂.trans e₁⟩

def RelayOnly (k : Kit G) : Dn G γ → Prop
  | .ret _ => True
  | .draw _ f => ∀ a, RelayOnly k (f a)
  | .ask (.inl c) f => (∀ d, Only (fun _ => True) (Approvals.answer k c d)) ∧ ∀ y, RelayOnly k (f y)
  | .ask (.inr e) _ => e.elim

theorem relay_path (k : Kit G) (last : LayerOutput G β → State G → Moulin.Proof.Box.X Bool) (X : Tables) {p : Dn G γ}
    (hp : RelayOnly k p) {d : Hosts G} {b : Lower k last × List Point} {r : γ} {d' : Hosts G}
    {b' : Lower k last × List Point} (u : Approvals.Path (GateRun k last X) p (d, b) r (d', b')) :
    Approvals.Path (GateAct k X) p d r d' ∧ b'.1 = b.1 := by
  induction p generalizing d b with
  | ret a =>
    obtain ⟨rfl, e⟩ := u
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    exact ⟨⟨rfl, rfl⟩, rfl⟩
  | draw q f ih => obtain ⟨a, u⟩ := u; obtain ⟨v, e⟩ := ih a (hp a) u; exact ⟨⟨a, v⟩, e⟩
  | ask x f ih =>
    rcases x with c | e
    · obtain ⟨y, ⟨d₁, b₁⟩, m, u⟩ := u
      obtain ⟨m', e₁⟩ := path_lower_only k last X (hp.1 d) m
      obtain ⟨v, e₂⟩ := ih y (hp.2 y) u
      exact ⟨⟨y, d₁, m', v⟩, e₂.trans e₁⟩
    · exact e.elim

theorem relayOnly_pure (k : Kit G) (a : γ) : RelayOnly k (pure a : Dn G γ) := trivial
theorem relayOnly_bind (k : Kit G) {p : Dn G α} {f : α → Dn G γ} (hp : RelayOnly k p) (hf : ∀ a, RelayOnly k (f a)) :
    RelayOnly k (p >>= f) := by
  induction p with
  | ret a => exact hf a
  | draw q g ih => exact fun a => ih a (hp a)
  | ask x g ih =>
    rcases x with c | e
    · exact ⟨hp.1, fun y => ih y (hp.2 y)⟩
    · exact e.elim
theorem relayOnly_map (k : Kit G) {p : Dn G α} (f : α → γ) (hp : RelayOnly k p) : RelayOnly k (f <$> p) := by
  rw [← bind_pure_comp]; exact relayOnly_bind k hp fun _ => trivial
theorem relayOnly_saying (k : Kit G) (w : OperatorCall G) : RelayOnly k (saying w) := by
  refine ⟨fun d => ?_, fun _ => trivial⟩
  show Only (fun _ => True) (w.answer k d)
  by_cases n : ∀ h, w ≠ .restart h
  · exact only_mono ((Road.Gate.still_word (k := k) (T := d.traces) w n) d rfl) fun _ _ => trivial
  · simp only [not_forall, not_not] at n; obtain ⟨h, rfl⟩ := n; trivial
theorem relayOnly_real (k : Kit G) (x : ByteMove G) (hx : Road.Gate.Inner x) : RelayOnly k (real x) := by
  refine ⟨fun d => ?_, fun _ => trivial⟩
  rcases hx with ⟨o, rfl⟩ | ⟨w, p, rfl⟩
  · exact ⟨Or.inl ⟨o, rfl⟩, fun _ => trivial⟩
  · exact ⟨Or.inr ⟨w, p, rfl⟩, fun _ => trivial⟩
theorem relayOnly_hashing (k : Kit G) (s : String) (parts : List Bytes) : RelayOnly k (hashing (G := G) s parts) :=
  relayOnly_map k _ (relayOnly_real k _ (Or.inr ⟨s, parts, rfl⟩))

theorem relayOnly_ite (k : Kit G) {c : Prop} [Decidable c] {p q : Dn G γ} (hp : RelayOnly k p) (hq : RelayOnly k q) :
    RelayOnly k (if c then p else q) := by split_ifs <;> assumption
theorem relayOnly_mapM (k : Kit G) (f : α → Dn G γ) (hf : ∀ a, RelayOnly k (f a)) :
    ∀ l : List α, RelayOnly k (l.mapM f) := by
  intro l
  induction l with
  | nil => exact relayOnly_pure k _
  | cons a l ih =>
    rw [List.mapM_cons]
    exact relayOnly_bind k (hf a) fun _ => relayOnly_bind k ih fun _ => relayOnly_pure k _
theorem relayOnly_passing (k : Kit G) (p : Proc G) {f : Proc G → Dn G (Proc G)} (hf : ∀ p, RelayOnly k (f p)) (r : Option Unit) :
    RelayOnly k (passing p f r) := by
  unfold passing; split_ifs
  · exact relayOnly_map k _ (hf p)
  · exact relayOnly_pure k _
theorem relayOnly_certRead (k : Kit G) (d : Bytes) : RelayOnly k (certRead (G := G) d) := by
  unfold certRead; split
  · split
    · exact relayOnly_map k _ (relayOnly_real k _ (Or.inl ⟨_, rfl⟩))
    · exact relayOnly_pure k _
  · exact relayOnly_pure k _
theorem relayOnly_approvalRead (k : Kit G) (nm m : Bytes) : RelayOnly k (approvalRead (G := G) nm m) :=
  relayOnly_map k _ (relayOnly_hashing k _ _)
theorem relayOnly_withdrawReads (k : Kit G) (p : Proc G) (m : Bytes) : RelayOnly k (p.withdrawReads m) :=
  relayOnly_map k _ (relayOnly_mapM k _ (fun n => relayOnly_approvalRead k n m) _)
theorem relayOnly_fileIn (k : Kit G) (d : Bytes) : RelayOnly k (fileIn (G := G) k d) := by
  unfold fileIn; split
  · exact relayOnly_map k _ (relayOnly_hashing k _ _)
  · exact relayOnly_pure k _

theorem relayOnly_approve (k : Kit G) (h : Party G) (p : Proc G) (d c m : Bytes) : RelayOnly k (p.approve k h d c m) := by
  unfold Proc.approve
  refine relayOnly_bind k (relayOnly_fileIn k d) fun o => ?_
  rcases o with _ | ⟨_, _, x⟩
  · exact relayOnly_pure k _
  · exact relayOnly_bind k (relayOnly_saying k _) fun r => relayOnly_passing k p
      (fun _ => relayOnly_bind k (relayOnly_approvalRead k _ _) fun _ => relayOnly_pure k _) r
theorem relayOnly_vouch (k : Kit G) (h : Party G) (p : Proc G) (rb : Bytes) : RelayOnly k (p.vouch h rb) := by
  unfold Proc.vouch; split
  · split_ifs
    · exact relayOnly_bind k (relayOnly_saying k _) fun r => relayOnly_passing k p
        (fun _ => relayOnly_bind k (relayOnly_hashing k _ _) fun _ => relayOnly_bind k (relayOnly_approvalRead k _ _) fun _ =>
          relayOnly_pure k _) r
    · exact relayOnly_pure k _
  · exact relayOnly_pure k _
theorem relayOnly_keyHashing (k : Kit G) (rho : Shared.Gauss.Key) (T : Vec 6 Fq) : RelayOnly k (keyHashing (G := G) rho T) :=
  relayOnly_bind k (relayOnly_real k _ (Or.inl ⟨_, rfl⟩)) fun _ => relayOnly_bind k (relayOnly_hashing k _ _) fun _ => relayOnly_hashing k _ _
theorem relayOnly_reshare (k : Kit G) (h : Party G) (p : Proc G) (joins : Bool) (d new : Bytes) (n : ℕ) :
    RelayOnly k (p.reshare k h joins d new n) := by
  unfold Proc.reshare
  refine relayOnly_bind k (relayOnly_fileIn k d) fun o => ?_
  rcases o with _ | ⟨_, _, x⟩
  · exact relayOnly_pure k _
  · dsimp only
    refine relayOnly_bind k ?_ fun _ => ?_
    · exact relayOnly_ite k (relayOnly_map k _ (relayOnly_keyHashing k _ _)) (relayOnly_pure k _)
    · split_ifs <;> first
        | exact relayOnly_pure k _
        | exact relayOnly_bind k (relayOnly_saying k _) fun r => relayOnly_passing k p
            (fun _ => relayOnly_map k _ (relayOnly_hashing k _ _)) r
theorem relayOnly_word (k : Kit G) (h : Party G) (p : Proc G) (f : Fault) (x : Public) : RelayOnly k (p.word k h f x) := by
  cases x with
  | approveKey =>
    simp only [Proc.word]; split_ifs
    · exact relayOnly_pure k _
    · exact relayOnly_bind k (relayOnly_saying k _) fun r => relayOnly_passing k p (fun _ => relayOnly_pure k _) r
  | approve d c m =>
    simp only [Proc.word]
    refine relayOnly_bind k (relayOnly_certRead k d) fun _ => ?_
    split_ifs
    · exact relayOnly_approve k h p d c m
    · exact relayOnly_pure k _
  | vouch rb => simp only [Proc.word]; split_ifs; exacts [relayOnly_vouch k h p rb, relayOnly_pure k _]
  | withdraw c m =>
    simp only [Proc.word]; split_ifs
    · exact relayOnly_bind k (relayOnly_withdrawReads k p _) fun _ => relayOnly_map k _ (relayOnly_saying k _)
    · exact relayOnly_pure k _
  | withdrawVouch rb =>
    simp only [Proc.word]
    exact relayOnly_bind k (relayOnly_hashing k _ _) fun _ => relayOnly_bind k (relayOnly_withdrawReads k p _) fun _ =>
      relayOnly_bind k (relayOnly_saying k _) fun _ => relayOnly_pure k _
  | withdrawVouches => simp only [Proc.word]; exact relayOnly_map k _ (relayOnly_saying k _)
  | approveResharing d new n => simp only [Proc.word]; exact relayOnly_bind k (relayOnly_certRead k d) fun _ => relayOnly_reshare k h p false d new n
  | approveJoining d new n =>
    simp only [Proc.word]
    refine relayOnly_bind k (relayOnly_certRead k d) fun _ => ?_
    split_ifs
    · exact relayOnly_pure k _
    · exact relayOnly_reshare k h p true d new n
  | _ => simp only [Proc.word]; exact relayOnly_pure k _

theorem relayOnly_ask (k : Kit G) (N : ℕ) (s : St G) (h : Party G) (x : Public) (hx : x.IsWord) (f : Fault) (c : ℕ) :
    RelayOnly k (St.ask k N s h x f c) := by
  unfold St.ask
  split
  · exact relayOnly_pure k _
  · split_ifs
    · cases x <;> simp only [Public.IsWord] at hx <;> dsimp only <;> split_ifs <;> first
        | exact relayOnly_map k _ (relayOnly_pure k _)
        | exact relayOnly_map k _ (relayOnly_certRead k _)
        | exact relayOnly_map k _ (relayOnly_word k h _ f _)
    · exact relayOnly_pure k _
theorem relayOnly_spawn (k : Kit G) (N : ℕ) (s : St G) (h : Party G) (ro hedge : Bytes) (c : ℕ) (f : Fault) :
    RelayOnly k (St.host k N (.spawn h ro hedge c f) s) := by
  simp only [St.host]; split_ifs
  · exact relayOnly_map k _ (relayOnly_saying k _)
  · exact relayOnly_pure k _

theorem fedSpawn (k : Kit G) (N : ℕ) (fin : α → St G → Dn G β) (out : β → D G (Bool × Win))
    (last : LayerOutput G β → State G → Moulin.Proof.Box.X Bool) (X : Tables) (h : Party G) (ro hedge : Bytes) (c : ℕ) (f : Fault)
    (u : Fin 3 → Sixty) (t : Beside k N fin out last) :
    ∀ res ∈ ((fedQ k N fin out last).step X (.spawn h ro hedge c f) u t).support, ∃ (s' : St G) (d' : Hosts G),
      Approvals.Path (GateAct k X) (St.host k N (.spawn h ro hedge c f) t.st) t.held (res.1, s') d' ∧ res.2.1 = (s', d', t.2.2) := by
  intro res hres
  obtain ⟨s', d', b', hpath, hres2⟩ := fed_path k N fin out last X (.spawn h ro hedge c f) u t res hres
  obtain ⟨hg, hb⟩ := relay_path k last X (relayOnly_spawn k N t.st h ro hedge c f) hpath
  refine ⟨s', d', hg, ?_⟩
  rw [hres2]
  have hb' : b' = feedBelow t u := hb
  rw [hb']; rfl
end Refine.MoulinMajorityFull
