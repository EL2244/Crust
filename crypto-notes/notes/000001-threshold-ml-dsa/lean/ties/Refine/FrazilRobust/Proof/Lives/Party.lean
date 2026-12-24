import Refine.FrazilRobust.Statement.Safe
import Refine.FrazilRobust.Proof.Rules.Simple
import Refine.FrazilRobust.Proof.Holder
import Refine.FrazilRobust.Proof.Party
/-! # Each call on a party goes on with a history of parts -/
noncomputable section
namespace Refine.FrazilRobust.Proof.Living
open Aeneas Aeneas.Std Aeneas.Std.WP Rust frazil_robust Refine.SeedEngine Refine.Frazil Fits
open frazil_robust.party (Party)
open Common (Bytes)
variable [X : Ext] {aes : Cipher} {M : Memory} {seen : List Bytes} {log : List Event}

theorem fixed {l a s more K s' more' K'} (h : Trail aes l a M seen s more K) (k : Trail aes l a M seen s' more' K') : s = s' ∧ more = more' := by
  induction h generalizing s' more' K' with
  | nil => cases k; exact ⟨rfl, rfl⟩
  | stop u => cases k with
    | stop v => cases ok_inj (u.symm.trans v); exact ⟨rfl, rfl⟩
    | go v _ => cases ok_inj (u.symm.trans v)
  | go u _ ih => cases k with
    | stop v => cases ok_inj (u.symm.trans v)
    | go v w => cases ok_inj (u.symm.trans v); obtain ⟨rfl, rfl⟩ := ih w; exact ⟨rfl, rfl⟩
theorem walk (l : List Part) : ∀ a M seen log, Lived aes M seen log → Fits.Ends (l.foldlM (takesPart aes) a) M fun _ N =>
    ∃ s more, Trail aes l a M seen s more N ∧ Lived aes N s (log ++ more) := by
  induction l with
  | nil => exact fun a M seen log h => .pure ⟨_, _, .nil, by simpa using h⟩
  | cons x l ih =>
    intro a M seen log h r N e
    rw [List.foldlM_cons] at e
    obtain ⟨c, t, u, v⟩ | ⟨c, t, u, v⟩ := acts_ok e
    · cases v
      exact ⟨_, _, .stop u, h.part M.word a x _ _ u⟩
    · obtain ⟨s, more, p, q⟩ := ih c t _ _ (h.part M.word a x _ _ u) r N v
      exact ⟨_, _, .go u p, by simpa only [List.append_assoc] using q⟩
theorem read (h : Lived aes M seen log) (b) : Fits.Ends (reads aes b) M fun _ N =>
    ∃ s more, Trail aes ((openUp b).getD []) ([], none) M seen s more N ∧ Lived aes N s (log ++ more) := by
  unfold reads
  cases e : openUp b with
  | none => exact .inside (fun _ => ⟨_, _, .nil, by simpa using h⟩) fun _ v => by cases ok_inj v
  | some l =>
    refine .bind (fun r t => r = .ok l ∧ t = M) (.last fun _ v => ⟨(ok_inj v).symm, rfl⟩) (fun _ _ v => nomatch v.1) fun _ _ ⟨u, v⟩ => ?_
    cases u; cases v
    refine .keep (walk l _ _ _ _ h) (fun _ _ => id) fun y _ q => .inside (fun _ => q) fun _ _ => ?_
    split
    exacts [.ite (fun _ => .throw q) fun _ => .pure q, .pure q]

theorem moved (h : Lived aes M seen log) (x : Ask) {a} (e : x.move aes M = .ok a) :
    ∃ seen' more, x.Logs aes M seen seen' more ∧ Lived aes a.2 seen' (log ++ more) := by
  have keep {N} (q : Lived aes N seen log) (A) : Lived aes { N with word := A } seen (log ++ []) := (List.append_nil log).symm ▸ q.last N.last A
  cases x with
  | answer n A b =>
    by_cases c : M.last.1 < n.val
    · obtain ⟨t, ⟨s, more, p, q⟩, z⟩ := answers_new (M := { M with word := A }) c (read (h.last M.last A) _) _ _ e
      exact ⟨s, more, ⟨t, by rwa [if_pos c]⟩, z ▸ q.last _ t.word⟩
    · rw [Ask.move, answers_old (N := { M with word := A }) c] at e
      cases ok_inj e
      exact ⟨_, _, ⟨_, by rw [if_neg c]; exact .nil⟩, keep h A⟩
  | abandon n =>
    cases ok_inj e
    refine ⟨_, _, ⟨rfl, rfl⟩, keep ?_ none⟩
    split
    exacts [h, h.abandon]
  | withdraw n => cases ok_inj e; exact ⟨_, _, ⟨rfl, rfl⟩, keep (h.withdraw _) none⟩
  | forget n => cases ok_inj e; exact ⟨_, _, ⟨rfl, rfl⟩, keep (h.forget _) none⟩
  | discard => cases ok_inj e; exact ⟨_, _, ⟨rfl, rfl⟩, keep h.discard none⟩

theorem new_fit (hX : Sound aes) {sh k claims fresh P} (hs : ShareOn Robust sh) (hk : Fit k) (few : Few claims.2.claims.val)
    (e : Party.new sh k claims fresh = .ok (.Ok P)) : FitHolder P.holder := by
  obtain ⟨seed, H⟩ := claims
  rw [starting_holds.1] at e
  obtain ⟨r, u, v⟩ := thenMap_ok e
  have new := (newHolders_holds aes hX).2 sh k seed H fresh few
  obtain ⟨h, rfl, rfl⟩ : ∃ h, r = .Ok h ∧ h = P.holder := by cases r <;> cases v; exact ⟨_, rfl, rfl⟩
  by_cases c : Seated sh.group k.terms H
  · have q := new.2 hs hk c
    rw [u, spec_ok] at q
    split at q
    · split at q
      · obtain ⟨_, ⟨⟩, -, -, -, q, -⟩ := q
        exact q
      · cases q
    · cases q
  · have q := new.1 c
    rw [u, spec_ok] at q
    cases q

theorem lives : Lives := fun aes hX => ⟨fun s P M h => by
  cases h with
  | new hs hk few e => exact .new _ (new_fit hX hs hk few e), fun M seen x => ⟨fun _ _ _ _ a b => by
  cases x with
  | answer => exact let ⟨_, a⟩ := a; let ⟨_, b⟩ := b; fixed a b
  | _ => exact ⟨a.1.trans b.1.symm, a.2.trans b.2.symm⟩, fun _ _ h e => moved h x e⟩⟩

end Refine.FrazilRobust.Proof.Living
