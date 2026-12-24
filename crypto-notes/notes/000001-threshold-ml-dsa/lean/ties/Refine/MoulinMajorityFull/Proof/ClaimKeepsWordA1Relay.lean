import Refine.MoulinMajorityFull.Proof.ClaimKeepsWordA1Seen
import Refine.MoulinMajorityFull.Proof.ClaimKeepsWordH1Own
import Refine.MoulinMajorityFull.Proof.ClaimKeepsWordWithdraw
open MoulinMajority MoulinMajority.Approvals
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Function Shared.Games Common
variable {G : Setup} {β : Type}

def OwnOk (k : Kit G) (X : Tables) (d : Hosts G) (h : Party G) (x : Report) (e : Party G × Report) : Prop :=
  Hosts.read k d h x.committee = some e ∧ x.Reads ∧ e.2.name = x.name ∧ e.2.origin = x.origin ∧
    X.keyHash e.2.rho e.2.t = X.keyHash x.rho x.t
def KeysIn (X : Tables) (x y : Report) (s : List Bytes) : Prop := (∀ z ∈ keyLog X x, z ∈ s) ∧ ∀ z ∈ keyLog X y, z ∈ s

variable {k : Kit G} {X : Tables}
theorem wpR_own (h : Party G) (x : Report) {d : Hosts G} {P : Option (Party G × Report) → Hosts G → Prop}
    (u : ∀ e, OwnOk k X d h x e → P (some e) (d.saw (keyLog X x ++ keyLog X e.2)))
    (v : (∀ e, ¬ OwnOk k X d h x e) → ∀ s, P none (d.saw s)) : WpR X (ownRecord k h x) d P := by
  rw [wpR_ownKeyShare]
  split
  · next he => exact v (fun e o => by rw [o.1] at he; cases he) []
  · next e he =>
    refine ⟨fun c => ?_, fun c => ?_⟩
    · have := u e ⟨he, c⟩
      simpa only [Hosts.saw, List.append_assoc] using this
    · have := v (fun e' o => c (by obtain ⟨o1, o2⟩ := o; rw [he] at o1; cases o1; exact o2)) (keyLog X x ++ keyLog X e.2)
      simpa only [Hosts.saw, List.append_assoc] using this

theorem wpR_approve (h : Party G) (f : File) (m : Bytes) (hm : m.take 1 ≠ [255]) (d : Hosts G) :
    WpR X ((OperatorCall.approve h f m).answer k) d fun r d' =>
      (r = some () ∧ Certifies X f.1 f.2 ∧ ∃ e s, OwnOk k X d h f.1 e ∧ KeysIn X e.2 f.1 s ∧
        d' = { d with approved := (h, e.2.name, m) :: d.approved, seen := s ++ d.seen }) ∨
      (r = none ∧ ¬ (Certifies X f.1 f.2 ∧ ∃ e, OwnOk k X d h f.1 e) ∧ ∃ s, d' = d.saw s) := by
  simp only [OperatorCall.answer]
  rw [wpR_bind, wpR_certified]; simp only []
  rw [wpR_bind, wpR_need]
  refine ⟨fun c => ?_, fun c => Or.inr ⟨rfl, fun u => c ⟨hm, decide_eq_true u.1⟩, _, rfl⟩⟩
  simp only []
  rw [wpR_bind]
  refine wpR_own h f.1 (fun e o => ?_) fun n s =>
    Or.inr ⟨rfl, fun u => ?_, s ++ [encode (label "holds" :: [f.1.write])], ?_⟩
  · simp only [wpR_modify]
    refine Or.inl ⟨trivial, of_decide_eq_true c.2, e, keyLog X f.1 ++ keyLog X e.2 ++ [encode (label "holds" :: [f.1.write])],
      o, ⟨fun z hz => by simp [hz], fun z hz => by simp [hz]⟩, ?_⟩
    simp only [Hosts.saw, List.append_assoc]
  · obtain ⟨e, o⟩ := u.2; exact n e o
  · simp only [Hosts.saw, List.append_assoc]

theorem wpR_vouch (h : Party G) (x : Report) (d : Hosts G) :
    WpR X ((OperatorCall.vouch h x).answer k) d fun r d' =>
      (r = some () ∧ ∃ e s, OwnOk k X d h x e ∧ KeysIn X e.2 x s ∧
        d' = { d with
          approved := (h, e.2.name, X.holding x.write) :: d.approved
          vouched := (e.1, x) :: d.vouched
          seen := s ++ d.seen }) ∨
      (r = none ∧ (∀ e, ¬ OwnOk k X d h x e) ∧ ∃ s, d' = d.saw s) := by
  simp only [OperatorCall.answer]
  rw [wpR_bind]
  refine wpR_own h x (fun e o => ?_) fun n s => Or.inr ⟨rfl, n, s, rfl⟩
  simp only []
  rw [wpR_bind, wpR_holding]
  simp only [wpR_modify]
  refine Or.inl ⟨trivial, e, encode (label "holds" :: [x.write]) :: (keyLog X x ++ keyLog X e.2), o,
    ⟨fun z hz => by simp [hz], fun z hz => by simp [hz]⟩, ?_⟩
  simp only [Hosts.saw, List.append_assoc, List.cons_append, List.nil_append]

variable {last : LayerOutput G β → State G → Moulin.Proof.Box.X Bool}
theorem wpRun_fileIn (dd : Bytes) {d : Hosts G} {b : Lower k last} {l : List Point}
    {P : Option (Bytes × Bytes × File) → Hosts G × Lower k last × List Point → Prop}
    (u : ∀ q, P (fileVal k X dd) (d, b, l ++ q)) : WpRun k last X (fileIn k dd) (d, b, l) P := by
  unfold fileIn fileVal at *
  rcases hf : fileParts dd with _ | ⟨r, rep, c⟩
  · simp only [hf] at u ⊢; rw [wpRun_pure]; simpa using u []
  · simp only [hf] at u ⊢; rw [wpRun_map]; exact wpRun_hashing _ _ (u _)
def Asked' (X : Tables) (y x : Report) (m : Bytes) (l : List Point) : Prop :=
  (∀ z ∈ keyLog X y, (Sum.inr (Fun.hash z) : Point) ∈ l) ∧ (∀ z ∈ keyLog X x, (Sum.inr (Fun.hash z) : Point) ∈ l) ∧
    approvalPt x.name m ∈ l
theorem asked_of {d d' : Hosts G} {l l' : List Point} {y x : Report} {s : List Bytes} (a : SeenIn d l d' l')
    (e : d'.seen = s ++ d.seen) (hk : KeysIn X y x s) (m : Bytes) : Asked' X y x m (l' ++ [approvalPt x.name m]) :=
  ⟨fun z hz => List.mem_append_left _ (a.mem e z (hk.1 z hz)), fun z hz => List.mem_append_left _ (a.mem e z (hk.2 z hz)),
    List.mem_append_right _ (List.mem_singleton_self _)⟩
def Approves (k : Kit G) (X : Tables) (d : Hosts G) (h : Party G) (df c : Bytes) (x : Report)
    (e : Party G × Report) : Prop :=
  Formed' c ∧ (∃ old y σ, fileVal k X df = some (old, y, x, σ) ∧ Certifies X x σ) ∧ OwnOk k X d h x e
theorem run_approve (N : ℕ) (s : St G) (h : Party G) (p : Proc G) (hp : s.procs h = some p) (f : Fault) (df c m : Bytes) (c₀ : ℕ)
    (d : Hosts G) (b : Lower k last) :
    WpRun k last X (St.ask k N s h (.approve df c m) f c₀) (d, b, []) fun r z => z.2.1 = b ∧
      (¬ (s.Passes k N h p (.approve df c m) ∧ c₀ < 2 ^ 64) → r = (.word false, s) ∧ z.1 = d) ∧
      (s.Passes k N h p (.approve df c m) ∧ c₀ < 2 ^ 64 →
        (∃ x e sn, Approves k X d h df c x e ∧
          r = (.word true, s.put h { p with calls := p.calls + 1, approved := (x.name, formatted c m) :: p.approved }) ∧
          z.1 = { d with approved := (h, e.2.name, formatted c m) :: d.approved, seen := sn } ∧
          Asked' X e.2 x (formatted c m) z.2.2) ∨
        ((∀ x e, ¬ Approves k X d h df c x e) ∧ r = (.word false, s.put h { p with calls := p.calls + 1 }) ∧
          ∃ sn, z.1 = { d with seen := sn })) := by
  by_cases hpass : s.Passes k N h p (.approve df c m) ∧ c₀ < 2 ^ 64
  swap
  · have h3 : ¬ (St.Passes k N s h p (.approve df c m) ∧ c₀ < 2 ^ 64 ∧
        (f.fails = true → ∀ d', Public.approve df c m ≠ .start d' ∧ Public.approve df c m ≠ .join d')) :=
      fun u => hpass ⟨u.1, u.2.1⟩
    simp only [St.ask, hp, if_neg h3, wpRun_pure]
    exact ⟨trivial, fun _ => ⟨trivial, trivial⟩, fun u => absurd u hpass⟩
  have h3 : St.Passes k N s h p (.approve df c m) ∧ c₀ < 2 ^ 64 ∧
      (f.fails = true → ∀ d', Public.approve df c m ≠ .start d' ∧ Public.approve df c m ≠ .join d') :=
    ⟨hpass.1, hpass.2, fun _ _ => ⟨nofun, nofun⟩⟩
  simp only [St.ask, hp, if_pos h3]
  rw [if_neg (fun e => e), wpRun_map]
  rw [show Proc.word k h { p with calls := p.calls + 1 } f (.approve df c m) = certRead df >>= fun _ =>
    if Formed' c then Proc.approve k h { p with calls := p.calls + 1 } df c m else pure (false, { p with calls := p.calls + 1 })
    from rfl, wpRun_bind]
  refine wpRun_certRead _ fun q₁ => ?_
  split_ifs with hc
  swap
  · rw [wpRun_pure]
    exact ⟨rfl, fun u => absurd hpass u, fun _ => Or.inr ⟨fun x e a => hc a.1, by rw [put_twice], d.seen, rfl⟩⟩
  unfold Proc.approve
  rw [wpRun_bind]
  refine wpRun_fileIn _ fun q₂ => ?_
  rcases hv : fileVal k X df with _ | ⟨old, y, x, σ⟩
  · simp only []
    rw [wpRun_pure]
    refine ⟨rfl, fun u => absurd hpass u, fun _ => Or.inr ⟨fun x e a => ?_, by rw [put_twice], d.seen, rfl⟩⟩
    obtain ⟨-, ⟨_, _, _, e1, -⟩, -⟩ := a
    rw [hv] at e1; cases e1
  simp only []
  rw [wpRun_bind]
  refine wpRun_saying _ ((wpR_approve h (x, σ) (formatted c m) (by simp [formatted]) d).mono fun r d' u l' hs => ?_)
  rcases u with ⟨rfl, cert, e, sn, o, hk, rfl⟩ | ⟨rfl, no, sn, rfl⟩
  · unfold passing
    rw [if_pos (show (some ()).isSome = true from rfl), wpRun_map, wpRun_bind]
    refine wpRun_approvalAt _ _ ?_
    rw [wpRun_pure]
    exact ⟨rfl, fun u => absurd hpass u, fun _ => Or.inl ⟨x, e, _, ⟨hc, ⟨old, y, σ, hv, cert⟩, o⟩, by rw [put_twice], rfl,
      asked_of hs rfl hk _⟩⟩
  · unfold passing
    rw [if_neg (by simp), wpRun_pure]
    refine ⟨rfl, fun u => absurd hpass u, fun _ => Or.inr ⟨fun x' e a => ?_, by rw [put_twice], _, rfl⟩⟩
    obtain ⟨-, ⟨_, _, _, e1, cert⟩, o⟩ := a
    rw [hv] at e1; cases e1
    exact no ⟨cert, e, o⟩
def Vouches (k : Kit G) (X : Tables) (d : Hosts G) (h : Party G) (rb : Bytes) (x : Report)
    (e : Party G × Report) : Prop := rb = x.write ∧ OwnOk k X d h x e
theorem run_vouch (N : ℕ) (s : St G) (h : Party G) (p : Proc G) (hp : s.procs h = some p) (f : Fault) (rb : Bytes) (c₀ : ℕ)
    (d : Hosts G) (b : Lower k last) :
    WpRun k last X (St.ask k N s h (.vouch rb) f c₀) (d, b, []) fun r z => z.2.1 = b ∧
      (¬ (s.Passes k N h p (.vouch rb) ∧ c₀ < 2 ^ 64) → r = (.word false, s) ∧ z.1 = d) ∧
      (s.Passes k N h p (.vouch rb) ∧ c₀ < 2 ^ 64 →
        (∃ x e sn, (f.confirms = true ∧ Vouches k X d h rb x e) ∧
          r = (.word true, s.put h { p with calls := p.calls + 1, approved := (x.name, X.holding rb) :: p.approved }) ∧
          z.1 = { d with
            approved := (h, e.2.name, X.holding rb) :: d.approved
            vouched := (e.1, x) :: d.vouched
            seen := sn } ∧
          Asked' X e.2 x (X.holding rb) z.2.2) ∨
        ((f.confirms = true → ∀ x e, ¬ Vouches k X d h rb x e) ∧ r = (.word false, s.put h { p with calls := p.calls + 1 }) ∧
          ∃ sn, z.1 = { d with seen := sn })) := by
  by_cases hpass : s.Passes k N h p (.vouch rb) ∧ c₀ < 2 ^ 64
  swap
  · have h3 : ¬ (St.Passes k N s h p (.vouch rb) ∧ c₀ < 2 ^ 64 ∧
        (f.fails = true → ∀ d', Public.vouch rb ≠ .start d' ∧ Public.vouch rb ≠ .join d')) := fun u => hpass ⟨u.1, u.2.1⟩
    simp only [St.ask, hp, if_neg h3, wpRun_pure]
    exact ⟨trivial, fun _ => ⟨trivial, trivial⟩, fun u => absurd u hpass⟩
  have h3 : St.Passes k N s h p (.vouch rb) ∧ c₀ < 2 ^ 64 ∧
      (f.fails = true → ∀ d', Public.vouch rb ≠ .start d' ∧ Public.vouch rb ≠ .join d') :=
    ⟨hpass.1, hpass.2, fun _ _ => ⟨nofun, nofun⟩⟩
  simp only [St.ask, hp, if_pos h3]
  rw [if_neg (fun e => e), wpRun_map]
  simp only [Proc.word, Proc.vouch]
  by_cases hm : f.confirms = true
  swap
  · rw [if_neg hm, wpRun_pure]
    exact ⟨rfl, fun u => absurd hpass u, fun _ => Or.inr ⟨fun z => absurd z hm, by rw [put_twice], d.seen, rfl⟩⟩
  rw [if_pos hm]
  rcases hr : reportIn rb with _ | x
  · simp only []
    rw [wpRun_pure]
    refine ⟨rfl, fun u => absurd hpass u, fun _ => Or.inr ⟨fun _ x e a => ?_, by rw [put_twice], d.seen, rfl⟩⟩
    rw [reportIn_eq_some.2 ⟨a.2.2.1, a.1.symm⟩] at hr; cases hr
  obtain ⟨reads, rfl⟩ := reportIn_eq_some.1 hr
  simp only []
  rw [if_pos trivial, wpRun_bind]
  refine wpRun_saying _ ((wpR_vouch h x d).mono fun r d' u l' hs => ?_)
  rcases u with ⟨rfl, e, sn, o, hk, rfl⟩ | ⟨rfl, no, sn, rfl⟩
  · unfold passing
    rw [if_pos (show (some ()).isSome = true from rfl), wpRun_map, wpRun_bind]
    refine wpRun_hashing _ _ ?_
    rw [wpRun_bind]
    refine wpRun_approvalAt _ _ ?_
    rw [wpRun_pure]
    refine ⟨rfl, fun u => absurd hpass u, fun _ => Or.inl ⟨x, e, _, ⟨hm, rfl, o⟩, by rw [put_twice]; rfl, rfl, ?_⟩⟩
    exact asked_of (hs.trans (SeenIn.same rfl fun z hz => List.mem_append_left _ hz)) rfl hk _
  · unfold passing
    rw [if_neg (by simp), wpRun_pure]
    refine ⟨rfl, fun u => absurd hpass u, fun _ => Or.inr ⟨fun _ x' e a => ?_, by rw [put_twice], _, rfl⟩⟩
    obtain rfl : x = x' := report_inj reads a.2.2.1 a.1
    exact no e a.2
end Refine.MoulinMajorityFull
