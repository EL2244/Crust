import Model.SB.UnlockB
import Model.SB.Acc
namespace E2E.SB
open MM Fields Classical Skel Skel.Dist E2E E2E.RO
attribute [local irreducible] unifT
variable {K : Kem1} {s : ISt K} {g : Gh K} {k : KS K} {nk cm : Nat}

section
variable {α : Type} (Ψ : α × KS K → Rat) (hΨ : ∀ x, 0 ≤ Ψ x) {B : Rat} (hB : 0 ≤ B)
include hΨ hB
theorem U_send (H : Inv s g) (hc : Calm s) {n : KN K} (hn : n ∈ s.names) (hp : isPair n) {c : KCall K} (hv : vtagCall c)
    {c' : RS K → Call K} (hc' : ∀ G, Good s g G → ∀ r, Rel s g k G r → c' r = .key (val s g G n) c)
    {F : Big → RS K → Rat} (hF : ∀ b, Fn (F b)) (f : ISt K → Big → KP K α)
    (IH : ∀ s' b, Ext s g s' g 0 → Calm s' → look s'.priv (n, c) = some b → U s' g k (F b) ≤ IV nk cm (f s' b) k Ψ + B) :
    U s g k (acc c' F) ≤ IV nk cm (s.send g.cd n c f) k Ψ + B := un_send Ψ hΨ hB H hc hn hp hv hc' hF f IH
theorem U_sendAll (l : List (Ent K)) (H : Inv s g) (hc : Calm s) (hl : ∀ x ∈ l, isPair x.1 ∧ vtagCall x.2 ∧ Read s g x)
    {F : RS K → Rat} (hF : Fn F) (f : ISt K → KP K α)
    (IH : ∀ s', Ext s g s' g 0 → Calm s' → (∀ x ∈ l, look s'.priv x ≠ none) → U s' g k F ≤ IV nk cm (f s') k Ψ + B) :
    U s g k F ≤ IV nk cm (ISt.sendAll g.cd l s f) k Ψ + B := un_sendAll Ψ hΨ hB hF f l s H hc hl IH
end
noncomputable def vkeyEnd (cd : Codec) (s : ISt K) (th : Y) (i : Id) (w : Wt) (r : List (Id × KN K)) : KP K (BA K × ISt K) :=
  let n : KN K := .vk th i w (r.map (·.1)) (r.map (·.2))
  if s.bytes n = none ∧ n ∉ s.names ∧ ∀ x ∈ r, s.Known th i w x then
    ISt.give { s with opened := (n, sumOf (r.map (s.tagOf th i w))) :: s.opened } n
  else if n ∈ s.names ∨ s.waiting th i w = [] then s.give n
  else ISt.sendAll cd ((n :: s.waiting th i w).flatMap ISt.secretTags) s fun s =>
    ISt.give { s with opened := (n, sumOf (r.map (s.tagOf th i w))) :: s.opened } n
theorem boxI_vkey (cd : Codec) (s : ISt K) (th i w l) : boxI cd true s (.vkey th i w l) =
    ISt.comps th i w (l.map fun x => (x.1, s.name x.2)) s fun s r => vkeyEnd cd s th i w r := rfl
theorem zip_fs {α β : Type} (r : List (α × β)) : (r.map (·.1)).zip (r.map (·.2)) = r := by rw [List.zip_map']; exact List.map_id' r
theorem mem_waiting {th i w} {n : KN K} : n ∈ s.waiting th i w ↔ ∃ ids l, n = .vk th i w ids l ∧ Wait s n := by
  unfold ISt.waiting
  rw [List.mem_eraseDups, List.mem_filter]
  constructor
  · rintro ⟨a, b⟩
    cases n <;> have b := of_decide_eq_true b <;> first | exact b.elim | skip
    obtain ⟨rfl, rfl, rfl, b'⟩ := b
    exact ⟨_, _, rfl, a, trivial, b'⟩
  · rintro ⟨ids, l, rfl, h⟩; exact ⟨h.1, decide_eq_true ⟨rfl, rfl, rfl, h.2.2⟩⟩
theorem mem_secretTags {th i w ids l} (hw : WF s g (.vk th i w ids l)) {x : Ent K} :
    x ∈ ISt.secretTags (.vk th i w ids l) ↔ ∃ y ∈ ids.zip l, isPair y.2 ∧ x = (y.2, .vtag y.1 i th w) := by
  simp only [ISt.secretTags, List.mem_filterMap]
  refine exists_congr fun y => and_congr_right fun hy => ?_
  rcases hw.2.1 y hy with ⟨t, rfl, _⟩ | ⟨p, _⟩
  · exact ⟨nofun, fun z => z.1.elim⟩
  · obtain ⟨j, n⟩ := y
    cases n <;> first | exact p.elim | exact ⟨fun z => ⟨trivial, (Option.some.inj z).symm⟩, fun z => z.2 ▸ rfl⟩
theorem vkey_open (H : Inv s g) {th i w} {r : List (Id × KN K)} (hw : WF s g (.vk th i w (r.map (·.1)) (r.map (·.2))))
    (hn : KN.vk th i w (r.map (·.1)) (r.map (·.2)) ∉ s.names) (hk : ∀ y ∈ r, s.Known th i w y) {x : RS K → Bytes}
    (hx : ∀ G, Good s g G → ∀ y, Rel s g k G y → x y = val s g G (.vk th i w (r.map (·.1)) (r.map (·.2)))) {F : RS K → Rat} (hF : Fn F) :
    Inv (pushOpen s (.vk th i w (r.map (·.1)) (r.map (·.2))) (sumOf (r.map (s.tagOf th i w)))) g ∧
    U s g k (fun y => F (pushN y (.val (x y)))) ≤
      U (pushOpen s (.vk th i w (r.map (·.1)) (r.map (·.2))) (sumOf (r.map (s.tagOf th i w)))) g k F := by
  have ho : Opened s (sumOf (r.map (s.tagOf th i w))) (.vk th i w (r.map (·.1)) (r.map (·.2))) := by
    simp only [Opened, zip_fs]; exact ⟨hk, trivial⟩
  refine ⟨H.pushOpen (by trivial) hn hw ho, Rat.le_trans (U_mono fun G hg y hy => le_of_eq' ?_) (U_pushOpen H (by trivial) hn hw ho hF)⟩
  have c := hw.2.1; rw [zip_fs] at c
  rw [hx G hg y hy]; simp only [val, zip_fs]
  rw [List.map_congr_left fun z hz => ctag_known (c z hz) (hk z hz)]
theorem U_vkey (H : Inv s g) (hc : Calm s) (th : Y) (i : Id) (w : Wt) (r : List (Id × KN K))
    (hw : WF s g (.vk th i w (r.map (·.1)) (r.map (·.2)))) (x : RS K → Bytes) (hs : ∀ r r', Same r r' → x r = x r')
    (hx : ∀ s₁, Ext s g s₁ g 0 → ∀ G, Good s₁ g G → ∀ y, Rel s₁ g k G y → x y = val s₁ g G (.vk th i w (r.map (·.1)) (r.map (·.2))))
    {F : RS K → Rat} (hF : Fn F) (Ψ : (BA K × ISt K) × KS K → Rat) (hΨ : ∀ x, 0 ≤ Ψ x) {B : Rat} (hB : 0 ≤ B)
    (IH : ∀ s₁ s', Ext s g s₁ g 0 → Inv s' g → Calm s' → s'.names = s.names ++ [.vk th i w (r.map (·.1)) (r.map (·.2))] →
      s'.made = s.made → s'.ro = s₁.ro → s'.seen = s₁.seen → s₁.opened.length ≤ s'.opened.length →
      U s' g k F ≤ Ψ ((.h s.names.length, s'), k) + B) :
    U s g k (fun y => F (pushN y (.val (x y)))) ≤ IV nk cm (vkeyEnd g.cd s th i w r) k Ψ + B +
      (s.names.length + s.ro.length) * w384 := by
  have z : 0 ≤ ((s.names.length : Rat) + s.ro.length) * w384 :=
    Rat.mul_nonneg (Rat.add_nonneg Rat.natCast_nonneg Rat.natCast_nonneg) w384_nn
  have up : ∀ {a b : Rat}, a ≤ b → a ≤ b + (s.names.length + s.ro.length) * w384 := fun h => by grind
  unfold vkeyEnd; dsimp only
  split
  · rename_i c
    obtain ⟨I, h1⟩ := vkey_open (k := k) H hw c.2.1 c.2.2 (hx s (Ext.rfl' H 0)) hF
    rw [IV_give]
    exact up (Rat.le_trans h1 (IH s _ (Ext.rfl' H 0) I (hc.pushOpen (by trivial) _) rfl rfl rfl rfl (Nat.le_succ _)))
  rename_i c1
  have cl : KN.vk th i w (r.map (·.1)) (r.map (·.2)) ∉ s.names → look s.opened (.vk th i w (r.map (·.1)) (r.map (·.2))) = none :=
    fun h => by
      cases e : look s.opened (.vk th i w (r.map (·.1)) (r.map (·.2))) with
      | none => rfl
      | some v => exact absurd (H.opened _ v e).1 h
  split
  · rename_i c2
    have fr : Fresh s (.vk th i w (r.map (·.1)) (r.map (·.2))) := by
      by_cases m : KN.vk th i w (r.map (·.1)) (r.map (·.2)) ∈ s.names
      · exact .inl m
      · refine .inr (.inr (.inr ⟨id, ⟨⟨⟨id, id, fun q => q.2 (cl m)⟩, cl m⟩, fun _ _ _ _ _ e => ?_, nofun⟩, fun _ _ _ _ _ e ids l q => ?_⟩))
        · cases e; rw [zip_fs]
          exact Classical.byContradiction fun q => c1 ⟨cl m, m, fun y hy => Classical.byContradiction fun p => q ⟨y, hy, p⟩⟩
        · cases e
          have := mem_waiting.2 ⟨ids, l, rfl, q⟩
          rw [c2.resolve_left m] at this; cases this
    have h1 := U_push (k := k) H hw fr hF (fun y => .val (x y)) fun G hg y hy => by
      rw [hx s (Ext.rfl' H 0) G hg y hy]; exact (if_neg id).symm
    have h2 := IH s _ (Ext.rfl' H 0) (H.push hw fr) (hc.push fr) rfl rfl rfl rfl (Nat.le_refl _)
    rw [IV_give]; exact Rat.le_trans h1 (Rat.add_le_add_right.2 h2)
  · rename_i c2
    have m : KN.vk th i w (r.map (·.1)) (r.map (·.2)) ∉ s.names := fun q => c2 (.inl q)
    have hF' : Fn fun y => F (pushN y (.val (x y))) :=
      ⟨fun a b h => by show F _ = F _; rw [hs a b h]; exact hF.resp _ _ (h.pushN _), fun _ => hF.nn _, fun _ => hF.le _⟩
    refine up (U_sendAll Ψ hΨ hB _ H hc (fun y hy => ?_) hF' _ fun s1 X c1' sent => ?_)
    · obtain ⟨n, hn, hy⟩ := List.mem_flatMap.1 hy
      obtain ⟨ids, l, rfl, wf⟩ : ∃ ids l, n = .vk th i w ids l ∧ WF s g n := by
        rcases List.mem_cons.1 hn with rfl | hn
        · exact ⟨_, _, rfl, hw⟩
        · obtain ⟨ids, l, rfl, q⟩ := mem_waiting.1 hn; exact ⟨_, _, rfl, H.wf _ q.1⟩
      obtain ⟨u, hu, p, rfl⟩ := (mem_secretTags wf).1 hy
      exact ⟨p, trivial, ((wf.2.1 u hu).resolve_left fun ⟨t, e, _⟩ => by rw [e] at p; exact p).2⟩
    · have kn : ∀ y ∈ r, s1.Known th i w y := fun y hy => by
        have hy' : y ∈ (r.map (·.1)).zip (r.map (·.2)) := by rwa [zip_fs]
        rcases hw.2.1 y hy' with ⟨t, rfl, _⟩ | ⟨p, _⟩
        · exact .inl ⟨t, rfl⟩
        · exact .inr (Option.isSome_iff_ne_none.2 (sent _ (List.mem_flatMap.2 ⟨_, List.mem_cons_self,
            (mem_secretTags hw).2 ⟨y, hy', p, rfl⟩⟩)))
      obtain ⟨I, h1⟩ := vkey_open (k := k) X.inv (hw.mono X.hid (fun _ h => h) X.priv) (X.names ▸ m) kn (hx s1 X) hF
      rw [IV_give, show ({ s1 with opened := _ :: s1.opened } : ISt K).names.length = s.names.length from congrArg List.length X.names]
      exact Rat.le_trans h1 (IH s1 _ X I (c1'.pushOpen (by trivial) _) (congrArg (· ++ [_]) X.names) X.made rfl rfl (Nat.le_succ _))

end E2E.SB
