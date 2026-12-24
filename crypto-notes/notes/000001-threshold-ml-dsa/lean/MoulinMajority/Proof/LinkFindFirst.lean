import MoulinMajority.Proof.CallWireStart
import MoulinMajority.Proof.LinkFindPlan
noncomputable section
namespace MoulinMajority.ByteBlame.Road.Empty
open Classical Finset Shared.Games Moulin.Proof Common MoulinMajority.Linking MoulinMajority.Linking.Keep MoulinMajority.Linking.Mch MoulinMajority.ByteBlame.Finding
variable {G : Setup} {k : Kit G} {g : Fix'} {m : CoordRuns G} {z z' : St G}

theorem start_first (B : Base k g) (hz : Good k g z) {j data y} (h : Makes k g (.start j data) z y z') :
    ∀ l ∈ z'.1.links[z.1.links.length]?, l.first = (wd z.2).runs.length := by
  let Q : Option Bytes → Wires G → Mach G → Prop := fun _ s' _ => ∀ l ∈ s'.links[z.1.links.length]?, l.first = (wd z.2).runs.length
  have no : Q none z.1 z.2 := by simp [Q]
  refine opening_rule k z.1 (fun q => ∀ σ, Road.On g z.2 σ → Tr k g q z.1 σ Q) (fun q => Tr k g q z.1 z.2 Q) (fun _ u => tr_get (u _ (.refl hz.2.2)))
    (fun _ _ => tr_fail no) (fun _ _ u σ c => tr_need (fun _ => no) fun _ => u σ c)
    (fun key _ u σ c => tr_soft (soft_keyHash B key) c.clean (fun _ _ => no) fun y σ' o => u y σ' (c.trans o))
    (fun parts t v keys _ σ c => ?_) y z'.1 z'.2 h
  unfold launch
  refine tr_need (fun _ => no) fun _ => tr_then (P := fun c _ => c = (wd σ).runs.length) (sure_down fun _ _ h => (h.does B.ok).1.2) ?_
  rintro _ σ₁ rfl
  rw [show wd σ = wd z.2 from congrArg (·.1) c.z]
  let I (s' : Wires G) : Prop := z.1.links.length ≤ s'.links.length ∧ ∀ l ∈ s'.links[z.1.links.length]?, l.first = (wd z.2).runs.length
  refine fun y s' σ' path => (path_keep (fun _ => True) ((?_ : Pres (fun _ => True) I _ fun _ => True) z.1 ⟨le_rfl, by simp⟩)
    (fun _ _ _ _ _ _ _ => trivial) trivial path).1.1.2
  refine pres_bind pres_down fun y _ => ?_
  split
  swap; · exact pres_fail
  refine pres_bind pres_sec fun _ _ => pres_bind (pres_mapM _ fun i => pres_bind pres_need fun _ _ => pres_bind pres_sec fun y _ => ?_) fun sent _ => ?_
  · split
    exacts [pres_pure, pres_fail]
  refine pres_ite (pres_bind pres_sec fun _ _ => ?_) ?_ <;>
  · refine pres_bind pres_sec fun _ _ => pres_bind (pres_mapM _ fun _ => pres_sec) fun _ _ => pres_bind (pres_modify fun s' u => ⟨u.1.trans (by simp), ?_⟩)
      fun _ _ => pres_bind (pres_modify fun s' u => ⟨u.1.trans (by simp), fun l e => ?_⟩) fun _ _ => pres_message _
    · intro l e
      rcases u.1.eq_or_lt with v | v
      · rw [v, Option.mem_def, List.getElem?_concat_length] at e; cases e; rfl
      · exact u.2 l ((List.getElem?_append_left v).symm.trans e)
    · rw [Option.mem_def, List.getElem?_set] at e; split_ifs at e with a b
      exacts [by cases e; rfl, absurd rfl a]

def Past' (e : ℕ) (F F' : Finding.Firsts G) : Prop := ∃ new, F' = new ++ F ∧ ∀ f ∈ new, f.1 ≠ e
theorem Past'.trans {e} {F F' F'' : Finding.Firsts G} (h : Past' e F F') (h' : Past' e F' F'') : Past' e F F'' := by
  obtain ⟨a, rfl, u⟩ := h; obtain ⟨b, rfl, v⟩ := h'
  exact ⟨b ++ a, (List.append_assoc ..).symm, fun f m => (List.mem_append.1 m).elim (v f) (u f)⟩
theorem firsts_move (ok : k.Ok) {x y} (h : Makes k g x z y z') : ∃ new, z'.2.2.firsts = new ++ z.2.2.firsts ∧
    ∀ f ∈ new, ∃ c l, Holds [c] x ∧ z.1.links[c]? = some l ∧ l.runBelow = .inl f.1 := by
  refine (path_keep (fun σ => ∃ new, σ.2.firsts = new ++ z.2.2.firsts ∧ ∀ f ∈ new, ∃ c l, Holds [c] x ∧ z.1.links[c]? = some l ∧
    l.runBelow = .inl f.1) (walk_answer x z.1) (fun v σ y σ' o ⟨new, e, u⟩ s => ?_) ⟨[], rfl, nofun⟩ h).2
  have d : σ'.2 = σ.2.note _ _ v y := (s.does ok).2
  rw [d]
  cases v with
  | step l r p =>
    rcases a : l.runBelow with e' | e' <;> simp only [Watch.note, a, Sum.elim_inl, Sum.elim_inr]
    · split_ifs
      exacts [⟨_ :: new, congrArg _ e, List.forall_mem_cons.2 ⟨o _ a.symm, u⟩⟩, ⟨new, e, u⟩, ⟨new, e, u⟩]
    · exact ⟨new, e, u⟩
  | sec x _ => cases x <;> exact ⟨new, e, u⟩
  | _ => exact ⟨new, e, u⟩
theorem past_move (ok : k.Ok) (hz : Good k g z) {x y c e} {l : Link G} (h : Makes k g x z y z') (at' : z.1.links[c]? = some l)
    (a : l.runBelow = .inl e) (n : ¬ Holds [c] x) : Past' e z.2.2.firsts z'.2.2.firsts := by
  obtain ⟨new, u, v⟩ := firsts_move ok h
  refine ⟨new, u, fun f m w => ?_⟩
  obtain ⟨c', l', b1, b2, b3⟩ := v f m
  exact n (hz.1.1.places c' c l' l b2 at' (b3.trans (w ▸ a.symm)) ▸ b1)
theorem past_free (F : Facts) (ok : k.Ok) (law : Lawful g) (hz : Good k g z) {cs c e} {l : Link G} (h : Free k g cs z z') (hc : c ∈ cs)
    (at' : z.1.links[c]? = some l) (a : l.runBelow = .inl e) : Past' e z.2.2.firsts z'.2.2.firsts := by
  induction h with
  | refl => exact ⟨[], rfl, nofun⟩
  | tail h₀ h ih =>
    obtain ⟨x, n, y, hy⟩ := h; obtain ⟨g₁, -, sp⟩ := free_frame F ok law hz h₀
    refine ih.trans (past_move ok g₁ hy (sp c hc l at').1 a fun u => n ?_)
    cases x <;> first | exact u.elim | exact List.mem_singleton.1 u ▸ hc
end MoulinMajority.ByteBlame.Road.Empty
