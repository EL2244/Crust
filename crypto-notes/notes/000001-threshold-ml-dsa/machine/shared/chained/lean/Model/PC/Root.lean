import Model.PC.Defs
import Model.PL.Eff
namespace E2E.PC
open Lean.Grind MM Fields Classical Skel

def Wr (s : World) : Prop := ∀ p d, s.disk p = some d → ∃ n k, .wrote n p k ∈ s.log
theorem Wr.init : Wr {} := fun _ _ c => nomatch c
theorem Wr.step {U named q} {s t : World} (w : Wr s) (e : PL.Eff U named s q t) : Wr t := by
  have keep : t.disk = s.disk → (∀ x ∈ s.log, x ∈ t.log) → Wr t := fun a b p d c =>
    let ⟨n, k, m⟩ := w p d (a ▸ c); ⟨n, k, b _ m⟩
  cases e with
  | same _ a _ b _ => exact keep a fun _ x => b ▸ x
  | put _ _ _ _ _ _ a _ b _ => exact keep a fun _ x => b ▸ x
  | approve _ _ _ _ a _ b _ => exact keep a fun _ x => b ▸ List.mem_cons_of_mem _ x
  | task _ _ _ _ _ _ a _ b _ => exact keep a fun _ x => b ▸ x
  | look _ _ _ a _ b _ => exact keep a fun _ x => b ▸ x
  | first _ _ _ _ _ _ _ _ _ _ _ _ a _ _ b _ => exact keep a fun _ x => b ▸ x
  | «begin» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ a _ b _ =>
    exact keep a fun _ x => b ▸ List.mem_append_right _ x
  | write _ P _ n k _ _ _ _ _ a _ b _ =>
    intro p d c
    by_cases z : p = P.p
    · exact ⟨n, k, by rw [b, z]; exact List.mem_cons_self⟩
    · rw [a, PA.upd_ne _ _ z] at c
      obtain ⟨n', k', m⟩ := w p d c
      exact ⟨n', k', b ▸ List.mem_cons_of_mem _ m⟩
theorem wr_ctrl (U cap E named) {s : World} (w : Wr s) (q : Cmd) : PL.All (fun r => Wr r.2) (ctrl U cap E named s q) :=
  PL.All.mono (fun _ e => w.step e) (PL.ctrl_eff U cap E named s q)

section
variable {U : Setup} {E : Env} {s : World} {h : VH} (I : PA.Core U E s h) (w : Wr s)
include I w
theorem wrote_of_stored {n i p k d} (st : h.Stored n i p k d) : .wrote n p k ∈ s.log := by
  obtain ⟨dk, r, cs, a1, a2, a3, a4, -⟩ := I.diskFact st
  obtain ⟨n', k', m⟩ := w p dk a1
  obtain ⟨i', d', st'⟩ : ∃ i d, h.Stored n' i p k' d := I.log _ m
  obtain ⟨dk', r', cs', b1, b2, b3, b4, -⟩ := I.diskFact st'
  cases Option.some.inj (a1.symm.trans b1)
  have en := a4.symm.trans b4
  injection en with n1 n2 n3 n4
  have : r' = r := by cases r'; cases r; simp_all
  subst this
  cases (List.getElem?_inj (List.getElem?_eq_some_iff.1 a3).1 I.nodup).1 (a3.trans b3.symm)
  rw [← a2, b2]; exact m

theorem rooted : Rooted s := by
  refine ⟨fun p d hd => ?_, I.nodup, fun n k k' ⟨⟨p, a⟩, r, hr, hk⟩ ⟨⟨p', b⟩, _⟩ => ?_⟩
  · obtain ⟨m, j, d0, st⟩ := I.disk p d hd
    obtain ⟨dk, rm, _, c1, -, c2, -, -, -, role, n, r, c5, c6, root, hk, -⟩ := I.diskFact st
    cases Option.some.inj (c1.symm.trans hd)
    refine ⟨n, r, c5, c6, ?_, r, c6, hk⟩
    rcases I.root_key root rm c2 with rfl | ⟨nk, k, kh, i, p', d', st'⟩
    · exact ⟨p, wrote_of_stored I w st⟩
    · rcases role with ⟨c, -⟩ | ⟨-, -, -, c⟩
      · exact absurd c nk
      · cases Option.some.inj (c.symm.trans kh)
        exact ⟨p', wrote_of_stored I w st'⟩
  · obtain ⟨i, d, st⟩ : ∃ i d, h.Stored n i p k d := I.log _ a
    obtain ⟨i', d', st'⟩ : ∃ i d, h.Stored n i p' k' d := I.log _ b
    exact I.key_unique hr hk st st'
end

theorem along_all {α : Type} {T : Prog VQ VA α} {h : VH} {P : α → VH → Prop} {p : α → Prop} (a : Along T h P) (b : PL.All p T) :
    Along T h fun x h' => P x h' ∧ p x := by
  induction T generalizing h with
  | ret x => exact ⟨a, b⟩
  | ask q k ih => exact fun y hy => ih y (a y hy) (b y)
  | coin d k ih => exact fun y hy => ih y (a y hy) (b y)

end E2E.PC
