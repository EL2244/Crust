import Model.AR.AdvB
import Model.AR.Box
import Model.AR.Seal
/-! A call of the oracle by the adversary. -/
namespace E2E.AR
open Lean.Grind MM Fields Classical Skel Skel.Dist E2E E2E.RO
variable {K : Kem1} {c : Cx} {x : SB K} {z : RW K} {s : RWorld K} {σ : Sh K} {L L' : AK.LSt K}
attribute [local irreducible] unifT TX

/-- L' is L with more own answers. -/
def Tabs (L L' : AK.LSt K) : Prop := L' = { L with t := L'.t } ∧ ∀ j v, look L.t j = some v → look L'.t j = some v
abbrev AdvQ (c : Cx) (s : RWorld K) (σ : Sh K) (L : AK.LSt K) (a : AK.BAA K × AK.LSt K) (y : SB K) (v : RW K) : Prop :=
  RInv c s y σ v ∧ Tabs L a.2
theorem same_names (hs : Same x z) : z.x.1.names = x.1.names := by rw [hs.rest]
theorem adv_pad (R : RInv c s x σ z) (t : Tabs L L') (b : Big) :
    TX c (AK.lowH .pad fun h => .ret (AK.BAA.adv b h, L')) x z (AdvQ c s σ L) := TX.pad (same_names R.inv.same) (TX.ret ⟨R.pad, t⟩)
theorem adv_own {j f} (H : ∀ L' b, Tabs L L' → TX c (f L' b) x z (AdvQ c s σ L)) : TX c (AK.own L j f) x z (AdvQ c s σ L) :=
  TX.coin fun r hr => H _ _ ⟨rfl, fun a v h => by
    rcases bx_lazy hr with ⟨_, e⟩ | ⟨e1, e⟩ <;> dsimp only <;> rw [e]
    · exact h
    · exact bx_keep e1 h⟩
theorem adv_ro (R : RInv c s x σ z) (q : Call K) :
    TX c (AK.lowB (.ro q) fun b => AK.lowH .pad fun h => .ret (AK.BAA.adv b h, L)) x z (AdvQ c s σ L) :=
  TX.lowB (by trivial) σ (Tri.ro q R.inv.same R.inv.sound R.inv.toInv0.used_known) fun a y b v ⟨e, B, N⟩ =>
    ⟨e, adv_pad (R.both B (N.mono fun k ⟨_, u, w⟩ => by
      refine ⟨fun _ _ _ _ e => ?_, fun _ _ _ _ _ e => ?_, fun _ _ e => ?_⟩ <;> rw [e] at u <;>
        rcases (opens_cases w).2 with a | a | a <;> rw [a] at u <;> cases u)) ⟨rfl, fun _ _ h => h⟩ a⟩
theorem adv_eval (R : RInv c s x σ z) (cool : Cool x) {h : Nat} (ht : Hot x (x.1.name h)) {d : KCall K} (k : d.kind ≠ none)
    (cl : AK.cls d ≠ none) :
    TX c (AK.lowB (.eval h d) fun b => AK.lowH .pad fun h => .ret (AK.BAA.adv b h, L)) x z (AdvQ c s σ L) := by
  have hs := R.inv.same; have so := R.inv.sound
  have hidden : hid d = true → noOwn d = true →
      TX c (AK.lowB (.eval h d) fun b => AK.lowH .pad fun h => .ret (AK.BAA.adv b h, L)) x z (AdvQ c s σ L) := fun a1 a2 =>
    TX.lowB (by trivial) σ (Tri.evalHot a1 a2 hs so fun u => R.inv.toInv0.hot_known u ht) fun a y b v ⟨e, sm, g, sy, ey, ev, k1, k2, _, N⟩ =>
      ⟨e, adv_pad (R.heat sm g sy (by rw [ev]) (by rw [ev]) k1 (fun k u => (k2 k u).imp_right fun q => by rw [q]; exact ht.grow g) (by rw [ey]) (by rw [ey])
        (by rw [ey]; exact fun _ _ _ _ _ h => h) (by rw [ey]; exact fun _ _ _ _ _ h => h) (by rw [ey]; exact fun _ h _ => .inl h)
        (N.mono fun _ q => by rw [q]; exact ht.grow g)) ⟨rfl, fun _ _ h => h⟩ a⟩
  cases d with
  | echo => exact hidden rfl rfl
  | late => exact hidden rfl rfl
  | nonce =>
    exact TX.lowB (by trivial) σ (Tri.loc (.getBig (by rfl)) hs so) fun a y b v ⟨e, B, _, N⟩ => ⟨e, adv_pad (R.allow B (N.mono fun k ⟨u, w⟩ =>
      ⟨fun _ _ _ e => absurd e (w _ _ _ _), fun _ _ _ e => absurd e (w _ _ _ _), fun _ _ _ _ _ e => (by rw [e] at u; cases u),
        fun _ _ _ e => absurd e (w _ _ _ _)⟩)) ⟨rfl, fun _ _ h => h⟩ a⟩
  | vtag i j th w =>
    have d0 : ∀ n, n ∉ dueAt x.1 (x.1.name h, .vtag i j th w) := fun n hn => by
      obtain ⟨_, _, m, th', i', w', ids, l, rfl, o, all⟩ := mem_dueAt.1 hn
      refine due_nil.1 so.due _ ⟨m, _, _, _, _, _, rfl, o, fun u hu => (all u hu).elim id fun q => (cool.at so th' w' i' ids l m u hu).elim id
        fun cd => (ht.not_cold ((Prod.mk.inj q).1 ▸ cd)).elim⟩
    exact TX.lowB (by trivial) σ (Tri.vtag hs so h i j th w fun n hn => absurd hn (d0 n)) fun a y b v ⟨e, S, o⟩ =>
      ⟨e, adv_pad (R.heat S.same S.grow S.sound (by rw [S.right]) (by rw [S.right]) (by rw [S.right]; exact fun _ h => h)
        (by rw [S.right]; exact fun _ h => .inl h) o.pend.1 o.link (by rw [o.names]; exact fun _ _ _ _ _ h => h)
        (fun _ _ _ _ _ h => ((o.vk _ _ _ _ _).1 h).resolve_right (d0 _)) (fun n h q => .inl ((o.opened n h q).resolve_right fun ⟨_, _, u, _⟩ => d0 _ u))
        fun k u q => (o.priv k u q).imp_right fun q => by rw [q]; exact ht.grow S.grow) ⟨rfl, fun _ _ h => h⟩ a⟩
  | _ => first | exact absurd rfl k | exact absurd rfl cl
theorem adv_open (R : RInv c s x σ z) {h : Nat} (ht : Hot x (x.1.name h)) (nv : isVal (x.1.name h) = false) {d : KCall K}
    (k : SB.runCall d ∨ SB.seedCall d) {f : Nat → BA K → AK.XP K (AK.BAA K × AK.LSt K)}
    (H : ∀ a u y v, RInv c s y σ v → TX c (f a u) y v (AdvQ c s σ L)) :
    TX c (AK.lowH (.q (.derive h d)) fun a => AK.low (.open a) (f a)) x z (AdvQ c s σ L) := by
  have p : hid d = false ∧ noOwn d = true ∧ (∀ i j th w, d ≠ .vtag i j th w) ∧ ∀ n, Secret (.der n d) := by
    cases d <;> first
      | exact ⟨rfl, rfl, nofun, fun _ => .inr (.inr rfl)⟩ | exact ⟨rfl, rfl, nofun, fun _ => .inr (.inl rfl)⟩ | exact k.elim False.elim False.elim
  refine TX.lowH (by trivial) σ ((Tri.loc (.getH (q := .derive h d) p.1) R.inv.same R.inv.sound).post (post_derive p.2.1 p.2.2.1))
    fun a y b v ⟨⟨e, B, _⟩, _, dn, pr⟩ => ⟨e, ?_⟩
  have nm := dn.sec nv
  exact TX.open (R.both B (.of_eq pr _)) (by rw [nm]; exact ht.grow B.grow) (nm ▸ p.2.2.2 _) (H a)

theorem stAdv (K : Kem1) : StAdv K := fun c q s x σ z R cool => by
  refine TX.top (T := (AK.boxL · (.adv q))) (Q := AdvQ c s σ x.2.L) (by rw [R.inv.same.rest]) ?_ fun a y v p e => ?_
  case refine_2 => rw [p.2.1, ← e]; exact p.1.tab (e ▸ p.2.2)
  cases q with
  | pub => exact adv_ro R _
  | key v d =>
    simp only [AK.boxL]
    split
    · rename_i e fe
      have he := List.mem_of_find?_eq_some fe
      have a := List.find?_some fe
      simp only [decide_eq_true_eq] at a
      obtain ⟨_, e1, e2⟩ := a
      have nv : isVal e.1 = false := by revert e1; cases e.1 <;> intro e1 <;> first | rfl | exact absurd e1.symm e2
      have lb := fun nh => R.inv.sound.label he nh nv
      refine TX.named (same_names R.inv.same) ?_
      split
      · rename_i k
        have lb := lb fun _ u => by rw [u] at e1; cases d <;> first | cases e1; done | exact k.elim False.elim False.elim
        refine adv_open R lb.1 lb.2 k fun a u y v R' => ?_
        cases u with
        | bytes => exact adv_own fun _ _ t => TX.ret ⟨R', t⟩
        | _ => exact TX.fail
      split
      · rename_i k
        exact adv_eval R cool (lb fun _ u => by rw [u] at e1; cases d <;> first | cases e1; done | exact k rfl).1 k e2
      split <;> exact adv_own fun _ _ t => adv_pad R t _
    · split
      · exact adv_own fun _ _ t => adv_pad R t _
      · exact adv_ro R _

end E2E.AR
