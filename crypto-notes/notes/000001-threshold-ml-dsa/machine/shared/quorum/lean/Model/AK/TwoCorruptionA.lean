import Model.AK.TwoPairA
namespace E2E.AK
open MM Fields Classical Skel Skel.Dist E2E E2E.RO E2E.SB
attribute [local irreducible] unifT
variable {K : Kem1} {s : NSt K} {t : Tab (Slot K)} {u : List (Slot K)} {o : OSt K} {α β : Type} {nk cm : Nat} {cd : Codec}
  {G : β × XS K → Rat} {l : LSt K} {x : XH K} {b : ISt K} {k : KX K} {g y : BH K}

/-- Tags that a sum has read are read again. -/
theorem send_two (m : List Await) (f : XP K β) : ∀ {x : XH K}, Rel2 g s t u o l (baseX x) b k → (∀ e ∈ m, Read s t g e) →
    ∃ x', Rel2 g s t u o l (baseX x') b k ∧ X cd nk cm G (sendL m f) x b k = X cd nk cm G f x' b k := by
  induction m with
  | nil => exact fun R _ => ⟨_, R, rfl⟩
  | cons e m ih =>
    intro x R h
    obtain ⟨h1, h2, h3⟩ := h e List.mem_cons_self
    obtain ⟨z, hz⟩ := Option.ne_none_iff_exists'.1 h3
    have j := R.jval h1 rfl
    have r : look b.ro (.key (jval b e.x.2) (.vtag e.x.1 e.i e.th e.w)) = some z := by
      rw [j.2, R.tb.sec _ (R.nr.mem h1) h2 _ rfl, hz]
    obtain ⟨x', a, c⟩ := ih (x := (.q e.call, .a (.big z)) :: x)
      { R with hs := R.hs.low (q := e.call) (a := .big z) rfl fun h => h } fun e y => h e (List.mem_cons_of_mem _ y)
    refine ⟨x', a, ?_⟩
    rw [← c]
    rw [sendL, lowB, Await.call, X_q (q := .eval e.x.2 (.vtag e.x.1 e.i e.th e.w)) ⟨R.hs.kind h1, nofun⟩ nofun nofun nofun, R_eval_val (b, k.1) _ _ j.1]
    exact E_lazy_some r _
theorem X_bind {γ : Type} (T : XP K γ) (f : γ → XP K β) :
    X cd nk cm G (T.bind f) x b k = X cd nk cm (fun r => X cd nk cm G (f r.1) r.2.1 r.2.2.1 r.2.2.2) T x b k := Prog.E_run_bind ..
theorem map_once {A B : Type} {f : A → B} {m : List A} (h : (m.map f).Nodup) {a c : A} (ha : a ∈ m) (hc : c ∈ m) (e : f a = f c) : a = c := by
  induction m with
  | nil => cases ha
  | cons d m ih =>
    rw [List.map_cons, List.nodup_cons] at h
    rcases List.mem_cons.1 ha with p | p <;> rcases List.mem_cons.1 hc with q | q
    · rw [p, q]
    · exact absurd (p ▸ e ▸ List.mem_map_of_mem q) h.1
    · exact absurd (q ▸ e ▸ List.mem_map_of_mem p) h.1
    · exact ih h.2 p q
theorem fm_congr {A B : Type} {f f' : A → Option B} {m : List A} (h : ∀ a ∈ m, f a = f' a) : m.filterMap f = m.filterMap f' := by
  induction m with
  | nil => rfl
  | cons a m ih => simp only [List.filterMap_cons, h a List.mem_cons_self, ih fun a y => h a (List.mem_cons_of_mem _ y)]

end E2E.AK
