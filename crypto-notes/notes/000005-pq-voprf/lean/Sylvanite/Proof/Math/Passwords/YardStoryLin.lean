import Sylvanite.Proof.Math.Passwords.YardStory
import Sylvanite.Proof.Math.Passwords.AccountSteps
import Sylvanite.Proof.Math.Passwords.WorksKit
/-! The story through the machine uses each session once. -/
namespace Sylvanite.Pw.Yard
open Final Harden Web Account
variable {K S St SK K' St' SK' α : Type} {F : Maps K St SK K' St' SK'} {shape : Bytes → Option Shape} {r : Rate}
  {rates : Rate × Rate} {tenant : Bytes}

theorem act_nat {now p p'} (h : NatA F (Next.map F.st) p p') (s) :
    NatP F (Prod.map (Next.map F.st) id) (act r now p s) (act r now p' s) :=
  (NatP.lift' (h _)).bind fun o => (NatP.lift_map (Next.map F.st) (by obtain ⟨_ | _, _⟩ := o <;> rfl)).bind fun _ => .pure' rfl
theorem answer_nat (keys t m s) : NatP F id (answer shape rates tenant keys t m s)
    (answer shape rates tenant (keys.map (Prod.map id F.sk)) t m s) :=
  .bind_id (nat_serve ..) fun _ => .bind_id (.need_id ..) fun _ => .pure' rfl
theorem visit_nat (keys t) {p p'} (h : NatA F (Next.map F.st) p p') (s) : NatP F (Prod.map (Next.map F.st) id)
    (visit shape r rates tenant keys t p s) (visit shape r rates tenant (keys.map (Prod.map id F.sk)) t p' s) :=
  (act_nat h s).bind (by
    rintro ⟨_ | _ | _, s⟩
    exacts [(answer_nat ..).bind_id fun _ => act_nat (nat_resume _ _) _, .throw' _, .throw' _])

theorem act_tr {now pre} {p : Act K (S × ℕ) SK _} (h : TrA pre p Next.held) (s) : TrP pre (act r now p s) (·.1.held) :=
  .bind [] (.lift' (h _)) (by simp [List.Subperm.refl]) fun o => by
    obtain ⟨_ | _, _⟩ := o
    exacts [Tr.pure' List.nil_subperm, Tr.pure' (by simp [orNil, Except.toOption, List.Subperm.refl])]
theorem visit_calm (keys t) {p : Act K (S × ℕ) SK _} (h : TrA [] p Next.held) (s) :
    CalmP (visit shape r rates tenant keys t p s) :=
  .bind [] (act_tr h s) (.refl _) (by
    rintro ⟨_ | _ | _, s⟩
    · rw [List.append_nil]
      exact .calm_bind (.calm_bind (tr_serve ..) fun _ => .calm_bind (.need ..) fun _ => .calm_pure _) fun _ =>
        (act_tr (tr_resume _ _) _).mono (.refl _) fun _ => List.nil_subperm
    all_goals exact .throw' _)

theorem nat_get {g : Home → Tale K St SK α} {g' : Home → Tale K' St' SK' α} {s} (h : NatP F id (g s s) (g' s s)) :
    NatP F id ((get >>= g) s) ((get >>= g') s) := h
theorem calm_get {g : Home → Tale K (S × ℕ) SK α} {s} (h : CalmP (g s s)) : CalmP ((get >>= g) s) := h
theorem nat_then {c : Tale K St SK (Next St)} {c' : Tale K' St' SK' (Next St')} {g : _ → Tale K St SK α} {g' s}
    (h : NatP F (Prod.map (Next.map F.st) id) (c s) (c' s)) (k : ∀ a s, NatP F id (g a s) (g' (a.map F.st) s)) :
    NatP F id ((c >>= g) s) ((c' >>= g') s) := h.bind fun o => k o.1 o.2
theorem calm_then {β} {c : Tale K (S × ℕ) SK β} {g : _ → Tale K (S × ℕ) SK α} {s} (h : CalmP (c s)) (k : ∀ a s, CalmP (g a s)) :
    CalmP ((c >>= g) s) := .calm_bind h fun o => k o.1 o.2

variable {t a decoy pw pw' s}
set_option maxHeartbeats 1000000 in
theorem story_nat (x y : Login.Both K SK) : NatP F id (story shape r rates tenant t a decoy pw pw' x y s)
    (story shape r rates tenant t a decoy pw pw' (x.map F) (y.map F) s) := by
  unfold story
  refine .map_id (nat_then (visit_nat [(x.kref, x.sk)] _ (nat_begin _ ⟨_, (x.kref, x.pk), [], _, _⟩ _) _) ?_)
  rintro (_ | _ | _) _
  · exact .pure' rfl
  · exact .pure' rfl
  dsimp only [Next.map]
  refine nat_then (visit_nat [(x.kref, x.sk)] _ (nat_begin _ ⟨_, (x.kref, x.pk), [], _, _⟩ _) _) ?_
  rintro (_ | _ | _) _
  · exact .pure' rfl
  · exact .pure' rfl
  dsimp only [Next.map]
  refine nat_then (visit_nat [(y.kref, y.sk), (x.kref, x.sk)] _ (nat_begin _ ⟨_, (y.kref, y.pk), [(x.kref, x.pk)], _, _⟩ _) _) ?_
  rintro (_ | _ | _) _
  · exact .pure' rfl
  swap
  · exact .pure' rfl
  dsimp only [Next.map]
  refine nat_then (visit_nat [(y.kref, y.sk), (x.kref, x.sk)] _ (nat_renew _ ⟨_, (y.kref, y.pk), [(x.kref, x.pk)], _, _⟩ _) _) ?_
  rintro (_ | _ | _) _
  · exact .pure' rfl
  · exact .pure' rfl
  dsimp only [Next.map]
  refine nat_get (nat_then (visit_nat [(y.kref, y.sk)] _ (nat_begin _ ⟨_, (y.kref, y.pk), [], _, _⟩ _) _) ?_)
  rintro (_ | _ | _) _
  · exact .pure' rfl
  swap
  · exact .pure' rfl
  dsimp only [Next.map]
  refine nat_then (visit_nat [(y.kref, y.sk)] _ (nat_renew _ ⟨_, (y.kref, y.pk), [], _, _⟩ _) _) ?_
  rintro (_ | _ | _) _
  · exact .pure' rfl
  · exact .pure' rfl
  dsimp only [Next.map]
  refine nat_then (visit_nat [(y.kref, y.sk)] _ (nat_begin _ ⟨_, (y.kref, y.pk), [], _, _⟩ _) _) ?_
  rintro (_ | _ | _) _
  exacts [.pure' rfl, .pure' rfl, nat_get (.pure' (id_eq _).symm)]

theorem story_calm (x y) : CalmP (story shape r rates tenant t a decoy pw pw' x y s : Party K (S × ℕ) SK _) := by
  unfold story
  refine .calm_map (calm_then (visit_calm _ _ (Account.tr_begin _ _ _) _) ?_)
  rintro (_ | _ | _) _
  · exact .calm_pure _
  · exact .calm_pure _
  refine calm_then (visit_calm _ _ (Account.tr_begin _ _ _) _) ?_
  rintro (_ | _ | _) _
  · exact .calm_pure _
  · exact .calm_pure _
  refine calm_then (visit_calm _ _ (Account.tr_begin _ _ _) _) ?_
  rintro (_ | _ | _) _
  · exact .calm_pure _
  swap
  · exact .calm_pure _
  refine calm_then (visit_calm _ _ (tr_renew _ _ _) _) ?_
  rintro (_ | _ | _) _
  · exact .calm_pure _
  · exact .calm_pure _
  refine calm_get (calm_then (visit_calm _ _ (Account.tr_begin _ _ _) _) ?_)
  rintro (_ | _ | _) _
  · exact .calm_pure _
  swap
  · exact .calm_pure _
  refine calm_then (visit_calm _ _ (tr_renew _ _ _) _) ?_
  rintro (_ | _ | _) _
  · exact .calm_pure _
  · exact .calm_pure _
  refine calm_then (visit_calm _ _ (Account.tr_begin _ _ _) _) ?_
  rintro (_ | _ | _) _
  exacts [.calm_pure _, .calm_pure _, calm_get (.calm_pure _)]

end Sylvanite.Pw.Yard
