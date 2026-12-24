import Model.AR.SlD
set_option linter.unusedSimpArgs false
namespace E2E.AR
open Lean.Grind MM Fields Classical Skel E2E E2E.RO Dist
variable {K : Kem1} {s b d : ISt K} {α β : Type} {R : α → β → Prop} {x : SB K} {z : RW K}
attribute [local irreducible] unifT ISt.send ISt.call

theorem mem_dueAt {b : ISt K} {k : GK K} {n : KN K} : n ∈ dueAt b k ↔ isVal k.1 = false ∧ look b.priv k = none ∧ n ∈ b.names ∧
    ∃ th i w ids l, n = .vk th i w ids l ∧ look b.opened n = none ∧
      ∀ u ∈ ids.zip l, b.Known th i w u ∨ (u.2, KCall.vtag u.1 i th w) = k := by
  unfold dueAt; split
  · rename_i h
    rw [mem_due]; unfold Due' ISt.Known
    simp only [h.1, h.2, true_and, Se.some_cons, _root_.or_assoc]
  · rename_i h; exact ⟨nofun, fun q => absurd ⟨q.1, q.2.1⟩ h⟩
namespace Se
theorem pc_comps (th : Y) (i : Id) (w : Wt) (t pd) (k : KL K) : ∀ (l : List (Id × KN K)) (s : ISt K), Wk s →
    ∀ {f : ISt K → List (Id × KN K) → KP K α} {f' : ISt K → List (Id × KN K) → KP K β},
    (∀ b r, Fr s b → Wk b → b = { s with ro := b.ro } → r.length = l.length → (∀ e ∈ l.zip r, CompN (b, k) th i w e.1 e.2) →
      PC R (f b r) (f' (re b t pd) r)) → PC R (ISt.comps th i w l s f) (ISt.comps th i w l (re s t pd) f')
  | [], s, W, _, _, h => h s [] (.refl s) W rfl rfl fun _ q => nomatch q
  | (j, n) :: l, s, W, f, f', h => by
    have step : ∀ s₁ u, Fr s s₁ → Wk s₁ → s₁ = { s with ro := s₁.ro } → CompN (s₁, k) th i w (j, n) u →
        PC R (ISt.comps th i w l s₁ fun s r => f s (u :: r)) (ISt.comps th i w l (re s₁ t pd) fun s r => f' s (u :: r)) :=
      fun s₁ u F W₁ e c₁ => pc_comps th i w t pd k l s₁ W₁ fun b r F' W' e' hl hz => h b _ (F.trans F') W' (by rw [e', e]) (by simp [hl])
        fun a ha => (List.mem_cons.1 ha).elim (fun q => q ▸ c₁.grow (F'.grow k)) (hz a)
    cases n with
    | val v => exact PC.call t pd rfl rfl rfl W fun b u F W' e q => step b _ F W' e ⟨u, q, rfl⟩
    | _ => exact step s _ (.refl s) W rfl rfl
theorem comps_fn {y : SB K} {th i w} : ∀ {l r r' : List (Id × KN K)}, r.length = l.length → r'.length = l.length →
    (∀ e ∈ l.zip r, CompN y th i w e.1 e.2) → (∀ e ∈ l.zip r', CompN y th i w e.1 e.2) → r = r'
  | [], [], [], _, _, _, _ => rfl
  | a :: l, u :: r, u' :: r', h, h', g, g' => by
    rw [show u = u' from (g (a, u) List.mem_cons_self).fn (g' (a, u') List.mem_cons_self), comps_fn (by simpa using h) (by simpa using h')
      (fun e he => g e (List.mem_cons_of_mem _ he)) fun e he => g' e (List.mem_cons_of_mem _ he)]
/-- The sum as the store below forms it. -/
structure Vk0 (x : SB K) (z : RW K) (th : Y) (i : Id) (w : Wt) (l : List (Id × Nat)) (a : BA K) (b : ISt K) (pd : List (Pend K)) : Prop where
  ans : a = .h x.1.names.length
  names : b.names = x.1.names ++ [b.name x.1.names.length]
  name : ∃ r : List (Id × KN K), r.length = l.length ∧ (∀ e ∈ (l.map fun u => (u.1, x.1.name u.2)).zip r, CompN (b, x.2) th i w e.1 e.2) ∧
    b.name x.1.names.length = .vk th i w (r.map (·.1)) (r.map (·.2))
  priv : b.priv = x.1.priv
  pend : b.pend = x.1.pend ∧ pd = z.x.1.pend
  link : b.link = x.1.link
  opened : b.opened = x.1.opened ∨ (b.name x.1.names.length ∉ x.1.names ∧ look x.1.opened (b.name x.1.names.length) = none ∧
    ∃ u, b.opened = (b.name x.1.names.length, u) :: x.1.opened)
theorem pc_vkey (cd : Codec) (hs : Same x z) (so : Sound x) (th : Y) (i : Id) (w : Wt) (l : List (Id × Nat))
    (one : ∀ ids u, .vk th i w ids u ∈ x.1.names → look x.1.opened (.vk th i w ids u) = none → ∃ r : List (Id × KN K),
      r.length = l.length ∧ (∀ e ∈ (l.map fun a => (a.1, x.1.name a.2)).zip r, CompN x th i w e.1 e.2) ∧
      ids = r.map (·.1) ∧ u = r.map (·.2)) :
    PC (Res x z (Vk0 x z th i w l)) (boxI cd true x.1 (.vkey th i w l)) (boxI cd true (re x.1 z.x.1.τ z.x.1.pend) (.vkey th i w l)) := by
  simp only [boxI]
  refine pc_comps th i w _ _ x.2 _ x.1 (wk_of so) fun b r F W e hl hz => ?_
  simp only [re_bytes, re_known, re_tagOf, show (re b z.x.1.τ z.x.1.pend).names = b.names from rfl]
  have en : b.names = x.1.names := by rw [e]
  have eo : b.opened = x.1.opened := by rw [e]
  have db := (due_ro e).trans so.due
  generalize hn : (KN.vk th i w (r.map (·.1)) (r.map (·.2)) : KN K) = n
  have nm : ∀ o, ISt.name { b with names := b.names ++ [n], opened := o } x.1.names.length = n := fun o => by simp [ISt.name, en]
  have cm : ∀ o, Fr b { b with names := b.names ++ [n], opened := o } → ∃ r : List (Id × KN K), r.length = l.length ∧
      (∀ e ∈ (l.map fun u => (u.1, x.1.name u.2)).zip r, CompN ({ b with names := b.names ++ [n], opened := o }, x.2) th i w e.1 e.2) ∧
      ISt.name { b with names := b.names ++ [n], opened := o } x.1.names.length = .vk th i w (r.map (·.1)) (r.map (·.2)) := fun o F' =>
    ⟨r, by simpa using hl, fun a ha => (hz a ha).grow (F'.grow _), (nm o).trans hn.symm⟩
  have bn : b.bytes n = look b.opened n := by rw [← hn]; rfl
  have zr : (r.map (·.1)).zip (r.map (·.2)) = r := by rw [List.zip_map', List.map_id']
  have Fs : Fr b { b with names := b.names ++ [n] } := Fr.shell b [n] (fun _ q => q) _
  split
  · rename_i hc
    have ho : look b.opened n = none := bn ▸ hc.1
    have F2 : Fr b { b with names := b.names ++ [n], opened := (n, sumOf (r.map (b.tagOf th i w))) :: b.opened } :=
      Fs.trans (.addOp (x := (n, _)) ho fun q => absurd (by rw [← hn]; rfl) q)
    refine .ret (res_of hs (b := { b with names := b.names ++ [n], opened := (n, sumOf (r.map (b.tagOf th i w))) :: b.opened }) (F.trans F2) ?_
      (due_nil.2 fun m ⟨d1, th', i', w', ids, u, q, o, d2⟩ => ?_) (by rw [e])
      ⟨by rw [en], by rw [nm, en], cm _ F2, by rw [e], ⟨by rw [e], rfl⟩, by rw [e],
        .inr (by rw [nm]; exact ⟨en ▸ hc.2.1, eo ▸ ho, _, by rw [eo]⟩)⟩)
    · subst hn; exact W.addVk _ ho [_] (by simp) fun u hu => hc.2.2 u (zr ▸ hu)
    · have ne : n ≠ m := fun q => by rw [← q, bx_self] at o; cases o
      exact due_nil.1 db m ⟨(List.mem_append.1 d1).resolve_right fun q => ne (List.mem_singleton.1 q).symm, th', i', w', ids, u, q,
        (bx_ne ne).symm.trans o, d2⟩
  rename_i hc
  have alone : n ∈ b.names ∨ b.waiting th i w = [] := byContradiction fun q => by
    obtain ⟨m, hm⟩ := List.exists_mem_of_ne_nil _ fun z => q (.inr z)
    have hm := List.mem_filter.1 (List.mem_eraseDups.1 hm)
    cases m with
    | vk th' i' w' ids u =>
      obtain ⟨rfl, rfl, rfl, o⟩ := _root_.of_decide_eq_true hm.2
      obtain ⟨r', a1, a2, rfl, rfl⟩ := one ids u (en ▸ hm.1) (eo ▸ o)
      have := comps_fn (y := (b, x.2)) hl (by simpa using a1) hz fun a ha => (a2 a ha).grow (F.grow x.2)
      exact q (.inl (by rw [← hn, this]; exact hm.1))
    | _ => simp at hm
  rw [if_pos alone, if_pos (show n ∈ b.names ∨ (re b z.x.1.τ z.x.1.pend).waiting th i w = [] from alone)]
  refine .ret (res_of hs (b := { b with names := b.names ++ [n] }) (F.trans Fs)
    ⟨fun m v q => (W.opened m v q).imp_right fun ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ => ⟨a1, a2, a3, a4, a5, a6, List.mem_append_left _ a7, a8⟩,
      W.own, W.cls, W.tagop, W.hsec, W.sent.push rfl rfl (fun _ _ q => q) fun _ _ _ _ _ m => by simp [← hn] at m⟩ (due_nil.2 fun m ⟨d1, th', i', w', ids, u, q, o, d2⟩ => ?_) (by rw [e])
    ⟨by rw [en], by rw [nm, en], cm _ Fs, by rw [e], ⟨by rw [e], rfl⟩, by rw [e], .inl eo⟩)
  by_cases hm : m ∈ b.names
  · exact due_nil.1 db m ⟨hm, th', i', w', ids, u, q, o, d2⟩
  · have : m = n := List.mem_singleton.1 ((List.mem_append.1 d1).resolve_left hm)
    subst this
    rw [← hn] at q; cases q
    exact hc ⟨bn ▸ o, hm, fun a ha => d2 a (zr.symm ▸ ha)⟩

end Se
end E2E.AR
