import MoulinMajority.Proof.LinkKeepPrimed
noncomputable section
namespace MoulinMajority.Linking.Keep
open Classical Finset Function Shared.Games Moulin.Proof Common
variable {G : Setup} {k : Kit G} {g : Fix'} {s s₀ : Wires G} {σ σ' : Mach G} {l : Link G} {x : Cut G} {c : ℕ} {common private' : Bytes}

theorem ok_reply (fa : Facts) (ok : k.Ok) (i : Inv k g s₀ σ) (m : s₀.links[c]? = some l) :
    Ok k g (l.reply k c common private') s₀ σ fun _ => Inv k g := by
  have M := (i.2 l (List.mem_of_getElem? m)).here i.1 (List.mem_of_getElem? m)
  unfold Link.reply
  refine ok_get (ok_need i fun o => ok_modify ?_)
  have i₁ := inv_close i m
  split
  swap; · exact ok_fail fun _ => i₁
  rename_i x cut
  have B : Reading k g s₀ { s₀ with links := s₀.links.set c { l with isOpen := false } } σ c l x common private' :=
    ⟨i, m, o, grows_set (new := []) m rfl fun _ => rfl, i₁, (origins_set (L := { l with isOpen := false }) (new := s₀.stored) m rfl).symm,
      List.getElem?_set_self (List.getElem?_eq_some_iff.1 m).1, cut⟩
  generalize ({ s₀ with links := s₀.links.set c { l with isOpen := false } } : Wires G) = s at i₁ B ⊢
  refine ok_t2 i₁ (cut_parts cut).1 (List.mem_append.2 ((mem_union.1 (mem_sdiff.1 M.2).1).imp mem_olds.2 mem_news.2))
    fun t2 => ok_then (ok_spoiled i₁) ?_
  rintro bad s σ₁ - ⟨rfl, r₁, e₁, ck⟩
  refine ok_ite (P := fun rid s' σ' => s' = s ∧ Still k g s σ₁ σ' ∧ sh σ' = sh σ₁ ∧
    if l.n = 0 then Hashed σ' "rid" (l.parts ++ (l.task.partyList ++ l.task.receiverList).map x.bytes) rid else rid = l.sid) ?_ ?_
  · split_ifs
    exacts [ok_mono (ok_hash _ _ r₁.inv) fun _ _ _ _ r => ⟨r.1, r.2.1, r.2.2.1, r.2.2.2.1⟩, ok_pure fun _ => ⟨rfl, .refl r₁.inv, rfl, rfl⟩]
  rintro rid s σ₂ - ⟨rfl, r₂, e₂, hr⟩
  refine ok_then (ok_hash _ _ r₂.inv) ?_
  rintro dg s σ₃ - ⟨rfl, r₃, e₃, hd, -⟩
  have e₃' : sh σ₃ = sh σ := e₃.trans (e₂.trans (congrArg (·.2.1) e₁))
  have r₃' := (r₁.trans r₂).trans r₃
  refine ok_ite (ok_keys fa ok B r₃' e₃') ?_
  rintro l₂ s σ₄ - ⟨rfl, r₄, el, k1, k0⟩
  obtain ⟨keys, runs, apart, rfl⟩ : ∃ keys runs apart, l₂ = taken l rid dg keys runs apart := ⟨_, _, _, el⟩
  refine ok_ite (P := fun a s' σ' => s' = s ∧ Still k g s σ₄ σ' ∧ σ'.1 = σ₄.1 ∧
    a = if l.n + 1 = 3 ∧ l.task.attempts ≠ 0 then audits g (encode [rid, x.word]) else 0) ?_ ?_
  · by_cases u : l.n + 1 = 3 ∧ l.task.attempts ≠ 0
    · rw [if_pos u, if_pos (show (taken l rid dg keys runs apart).n = 3 ∧ _ from u)]
      exact ok_mono (ok_idle r₄.inv trivial) fun _ _ _ _ u => ⟨u.1, u.2.1, u.2.2.1, eq_of_heq (u.2.2.2.2.1.2 _ rfl)⟩
    · rw [if_neg u, if_neg (show ¬ ((taken l rid dg keys runs apart).n = 3 ∧ _) from u)]
      exact ok_pure fun _ => ⟨rfl, .refl r₄.inv, rfl, rfl⟩
  rintro a s σ₅ - ⟨rfl, r₅, e₅, rfl⟩
  have e₅' : sh σ₅ = sh σ₄ := congrArg (·.2.1) e₅
  have P := primed_of ok B ((r₃'.trans r₄).trans r₅) t2 ck
    (by split_ifs at hr ⊢; exacts [hr.mono ((r₃.trans r₄).trans r₅).grows, hr]) (hd.mono (r₄.trans r₅).grows)
    (fun n => ⟨e₅'.trans ((k1 n).1.trans e₃'), (k1 n).2⟩) fun n => ⟨(k0 n).1, fun r h => by
      have := (k0 n).2 r h; unfold Keys KeyedBy Belongs Ctx Hashed sh lg at this ⊢; rw [e₅]; exact this⟩
  exact ok_tail P fa ok fun live => (fit G.point l.task.parties l.task.f ((taken l rid dg keys runs apart).common x s₀
    (if l.n + 1 = 3 ∧ l.task.attempts ≠ 0 then audits g (encode [rid, x.word]) else 0) common).list).elim 0
      fun y => (List.range live).countP fun n => (y 0 n).1 = 1
end MoulinMajority.Linking.Keep
