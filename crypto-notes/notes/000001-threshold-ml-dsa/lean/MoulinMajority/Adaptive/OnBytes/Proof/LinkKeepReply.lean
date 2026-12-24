-- Counterpart under static corruption: `MoulinMajority.Proof.LinkKeepReply`.
import MoulinMajority.Adaptive.OnBytes.Proof.LinkKeepPrimed
import MoulinMajority.Adaptive.OnBytes.Proof.LinkActBase
noncomputable section
namespace MoulinMajority.Adaptive.OnBytes.Linking.Keep
open Classical Finset Function Shared.Games Moulin.Proof Common
attribute [local instance] noBad
variable {G : Setup} {k : Kit G} {g : Fix'} {s s₀ : Wires G} {σ σ' : Mach G} {l : Link G} {x : Cut G} {c : ℕ} {common private' : Bytes}

theorem ok_if {β : Type} {c : Prop} [Decidable c] {p q : W G β} {Q} (h : c → Ok k g p s σ Q) (h' : ¬ c → Ok k g q s σ Q) :
    Ok k g (if c then p else q) s σ Q := by split_ifs with u; exacts [h u, h' u]
theorem ok_wide {β : Type} {f : Option ℕ → W G β} {Q} (i : Inv k g s σ) (h : Party G)
    (u : ∀ c σ', Still k g s σ σ' → (∀ l x bad, Checked σ l x bad → Checked σ' l x bad) → σ'.2.Unused c → (∀ o ∈ origins s, c ∉ o.seeds) →
      (sh σ').namesOf[c]? = some (some h) → Ok k g (f (some c)) s σ' Q) :
    Ok k g (down (.sec (.source h)) >>= fun _ => (some <$> down (.sec .seed)) >>= f) s σ Q := by
  refine ok_then (ok_source i h) ?_
  rintro _ s σ₁ - ⟨rfl, r₁, e₁, -⟩
  refine ok_bind (ok_map (ok_mono (Act.ok_and (Act.ok_seed r₁.inv) (ok_down (Q := fun y _ σ' => Does k g (.sec .seed) σ₁ y σ') fun _ _ d _ => d)) ?_))
  rintro c s σ₂ - ⟨⟨rfl, r₂, -⟩, ⟨-, ⟨a1, a2⟩, -⟩, a4⟩
  have F := r₁.inv.1
  have a1 : c = (sh σ₁).names.length := a1
  have a2 : sh σ₂ = { sh σ₁ with names := (sh σ₁).names ++ [.inl (sh σ₁).names.length], namesOf := (sh σ₁).namesOf ++ [(sh σ₁).owner] } := a2
  have old (o) (m : o ∈ origins s) : c ∉ o.seeds := fun v => (F.names.2 c ((F.made o m).1.seeds.2.1 v)).ne a1
  refine u c σ₂ (r₁.trans r₂) (fun l x bad v => ?_) ⟨?_, fun v => ?_, fun y m => ?_, fun y m v => ?_⟩ old ?_
  · unfold Checked pairOf at v ⊢; rw [a2, e₁]; exact v
  · rw [a4]; exact List.mem_cons_self
  · rw [a4] at v; exact (F.fell.out c v).1.ne a1
  · obtain ⟨-, -, ⟨r, -, d⟩, -⟩ := F.firsts.1 y (r₂.firsts ▸ m); exact old (stat y.2.2) d.origin
  · exact (F.names.2 _ (F.fell.wides y (r₂.wides ▸ m)).1).ne (v.symm.trans a1)
  · rw [a2, a1, ← F.fell.lens.2.2, e₁]; exact get_last ..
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
  refine ok_t2 i₁ (cut_parts cut).1 (List.mem_append.2 ((mem_union.1 M.2).imp mem_olds.2 mem_news.2))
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
  have tail (w σ₆) (r₆ : Still k g s σ₅ σ₆) (e₆ : l.n = 0 → σ₆ = σ₅) (c₆ : ∀ l x bad, Checked σ₅ l x bad → Checked σ₆ l x bad)
      (kw : if l.n + 1 = 23 ∧ l.task matches .keygen _ then ∃ c, w = some c ∧ σ₆.2.Unused c ∧ (∀ o ∈ origins s, c ∉ o.seeds) ∧
        (sh σ₆).namesOf[c]? = some (some (k.host l.party)) else w = l.wide) :=
    ok_tail (primed_of ok B (((r₃'.trans r₄).trans r₅).trans r₆) t2
      (fun n => c₆ _ _ _ (by unfold Checked at ck ⊢; rw [e₅', (k1 n).1, e₃']; exact ck))
      (by split_ifs at hr ⊢; exacts [hr.mono (((r₃.trans r₄).trans r₅).trans r₆).grows, hr]) (hd.mono ((r₄.trans r₅).trans r₆).grows)
      (fun n => (k1 n).2) (fun n => by
        have := k0 n; rw [e₆ n]; rcases σ₅ with ⟨z₅, μ₅⟩; obtain rfl : z₅ = σ₄.1 := e₅; exact this) kw) fa ok
      fun live => (fit G.point l.task.parties l.task.f ((taken l rid dg keys runs apart).common x s₀
        (if l.n + 1 = 3 ∧ l.task.attempts ≠ 0 then audits g (encode [rid, x.word]) else 0) common).list).elim 0
          fun y => (List.range live).countP fun n => (y 0 n).1 = 1
  refine ok_if (fun u => ?_) fun u => ?_
  · replace u : l.n + 1 = 23 ∧ l.task matches .keygen _ := u
    exact ok_wide r₅.inv _ fun c σ₆ r₆ c₆ a1 a2 a3 => tail _ σ₆ r₆ (fun n => by omega) c₆ ((if_pos u).mpr ⟨c, rfl, a1, a2, a3⟩)
  · exact tail _ σ₅ (.refl r₅.inv) (fun _ => rfl) (fun _ _ _ v => v) ((if_neg u).mpr rfl)
end MoulinMajority.Adaptive.OnBytes.Linking.Keep
