import MoulinHelped.Proof.CallFlowRekey
import MoulinHelped.Proof.GatePlan
import MoulinHelped.Proof.PostPlan
open MoulinHelped.ByteBlame.Road.Empty
noncomputable section
namespace MoulinHelped.ByteBlame.Road.Gate.Empty
open Classical Finset Shared.Games Moulin.Proof Common MoulinHelped.Linking MoulinHelped.Linking.Keep MoulinHelped.Linking.Mch MoulinHelped.ByteBlame.Finding MoulinHelped.ByteBlame.Road.Empty
open Moulin.Engine (nth)
variable {G : Setup} {α β γ δ : Type} {k : Kit G} {g : Fix'} {N : ℕ}

variable (k g N) in
def WxM : HubbedM G α → St G → Ledger G → Finset (Party G) → (α → St G → Ledger G → Finset (Party G) → Prop) → Prop
  | .ret a, z, ω, X, Q => Q a z ω X
  | .draw p f, z, ω, X, Q => ∀ b ∈ p.support, WxM (f b) z ω X Q
  | .ask (.inl (.inl x)) f, z, ω, X, Q =>
      (∀ y z', Makes k g x z y z' → WxM (f y) z' ω X Q) ∧ ∀ y, Skips x y → WxM (f y) z ω (X ∪ muted z.1 x) Q
  | .ask (.inl (.inr none)) f, z, ω, X, Q => WxM (f z.1.links.length) z ω X Q
  | .ask (.inl (.inr (some x))) f, z, ω, X, Q => ∀ a z', X ⊆ a.mute → Free k g x.1.1 z z' → WxM (f a) z' ω ∅ Q
  | .ask (.inr x) f, z, ω, X, Q => ∀ y ∈ x.law.support, WxM (f y) z (Empty.noted g N z ω x y) X Q
theorem wx_iff {p : HubbedM G α} {z ω U Q} : WqM k g N p z ω U Q ↔ WxM k g N p z ω U fun a z ω _ => Q a z ω := by
  induction p generalizing z ω U with
  | ret a => rfl
  | draw p f ih => exact forall₂_congr fun b _ => ih b
  | ask x f ih =>
    rcases x with (x | _ | x) | x
    exacts [and_congr (forall₃_congr fun _ _ _ => ih _) (forall₂_congr fun _ _ => ih _), ih _, forall₄_congr fun _ _ _ _ => ih _,
      forall₂_congr fun _ _ => ih _]
theorem wx_bind {p : HubbedM G α} {f : α → HubbedM G β} {z ω U Q} :
    WxM k g N (p.bind f) z ω U Q ↔ WxM k g N p z ω U fun a z ω U => WxM k g N (f a) z ω U Q := by
  induction p generalizing z ω U with
  | ret a => rfl
  | draw p f ih => exact forall₂_congr fun b _ => ih b
  | ask x f ih =>
    rcases x with (x | _ | x) | x
    exacts [and_congr (forall₃_congr fun _ _ _ => ih _) (forall₂_congr fun _ _ => ih _), ih _, forall₄_congr fun _ _ _ _ => ih _,
      forall₂_congr fun _ _ => ih _]
theorem WxM.mono {p : HubbedM G α} {z ω U Q Q'} (h : WxM k g N p z ω U Q) (u : ∀ a z ω U, Q a z ω U → Q' a z ω U) : WxM k g N p z ω U Q' := by
  induction p generalizing z ω U with
  | ret a => exact u _ _ _ _ h
  | draw p f ih => exact fun b hb => ih b (h b hb)
  | ask x f ih =>
    rcases x with (x | _ | x) | x
    exacts [⟨fun y z' r => ih _ (h.1 y z' r), fun y r => ih _ (h.2 y r)⟩, ih _ h, fun a z' e r => ih _ (h a z' e r), fun y r => ih _ (h y r)]
variable (k g N) in
def Like' (R : α → β → Prop) (p : HubM G α) (q : HubM G β) : Prop :=
  ∀ m z ω U (P : α → CoordRuns G → St G → Ledger G → Finset (Party G) → Prop) (Q : β → CoordRuns G → St G → Ledger G → Finset (Party G) → Prop),
  (∀ a b, R a b → ∀ m z ω U, Q b m z ω U → P a m z ω U) → WxM k g N (q m) z ω U (fun r => Q r.1 r.2) → WxM k g N (p m) z ω U fun r => P r.1 r.2
theorem Like'.bind {R : α → β → Prop} {R' : γ → δ → Prop} {p : HubM G α} {q : HubM G β} {f f'} (h : Like' k g N R p q)
    (u : ∀ a b, R a b → Like' k g N R' (f a) (f' b)) : Like' k g N R' (p >>= f) (q >>= f') := fun m z ω U P Q w v =>
  wx_bind.2 (h m z ω U (fun a m z ω U => WxM k g N (f a m) z ω U fun r => P r.1 r.2) (fun b m z ω U => WxM k g N (f' b m) z ω U fun r => Q r.1 r.2)
    (fun a b r m z ω U => u a b r m z ω U P Q w) (wx_bind.1 v))
theorem like_pure {R : α → β → Prop} {a b} (h : R a b) : Like' k g N R (pure a) (pure b) := fun _ _ _ _ _ _ w v => w a b h _ _ _ _ v
theorem like_up {R : α → β → Prop} {p : Coordinator G α} {q : Coordinator G β} (h : Twins R p q) : Like' k g N R (Finding.up p) (Finding.up q) := fun m z ω U P Q w => by
  have := h m
  unfold Finding.up
  generalize p m = x, q m = y at this
  induction this generalizing z U with
  | @ret a b r => obtain ⟨a, _⟩ := a; obtain ⟨b, _⟩ := b; obtain ⟨r, rfl⟩ := r; exact w a b r _ _ _ _
  | draw p _ ih => exact fun v b hb => ih b _ _ (v b hb)
  | ask x _ ih =>
    rcases x with x | _ | x
    exacts [fun v => ⟨fun y z' r => ih _ _ _ (v.1 y z' r), fun y r => ih _ _ _ (v.2 y r)⟩, fun v => ih _ _ _ v,
      fun v a z' e r => ih _ _ _ (v a z' e r)]
theorem like_then {R' : γ → δ → Prop} {p q : Coordinator G α} {f f'} (h : p = q) (u : ∀ a, Like' k g N R' (f a) (f' a)) :
    Like' k g N R' (Finding.up p >>= f) (Finding.up q >>= f') := (like_up (.of_eq h)).bind fun a _ e => e ▸ u a
theorem like_ite {R : α → β → Prop} {c c' : Prop} {_ : Decidable c} {_ : Decidable c'} {p p' : HubM G α} {q q' : HubM G β} (e : c ↔ c')
    (u : Like' k g N R p q) (u' : Like' k g N R p' q') : Like' k g N R (if c then p else p') (if c' then q else q') := by
  by_cases h : c
  exacts [by rwa [if_pos h, if_pos (e.1 h)], by rwa [if_neg h, if_neg (mt e.2 h)]]
theorem like_refl (p : HubM G α) : Like' k g N Eq p p := fun _ _ _ _ _ _ w v => v.mono fun a => w a.1 a.1 rfl a.2
variable (S : Finset (Party G)) (K : Size) (key : KeyInfo) (x y : ℕ × ℕ)
theorem like_nu (l : Link G) (h : RoundLog G) : Like' k g N Eq (mark (.nu (lk S K key x l) (hk S K key x h)))
    (mark (.nu (lk S K key y l) (hk S K key y h))) := fun m z ω U P Q w v nu r => by
  have e : Empty.noted g N z ω (.nu (lk S K key x l) (hk S K key x h)) nu = Empty.noted g N z ω (.nu (lk S K key y l) (hk S K key y h)) nu := by
    have e1 (F sh) : Guessed' g N F sh (lk S K key x l) (hk S K key x h) = Guessed' g N F sh (lk S K key y l) (hk S K key y h) := by
      simp only [Guessed', keyHash', octets_twin S K key x y]; rcases K with ⟨K, _ | k, w, T⟩ <;> rfl
    have e2 (t : Task G) : (hk S K key x h).map (fun e => ({ e.1 with task := t }, e.2)) = (hk S K key y h).map fun e => ({ e.1 with task := t }, e.2) := by
      simp only [List.map_map]; rfl
    unfold Empty.noted Ledger.note; dsimp only; rw [e1, e2]
  exact w _ _ rfl _ _ _ _ (e ▸ v nu r)
theorem earlyM_like (task : Bytes) (p : PreCommit G (PrepResult G)) : ∀ l h v r c, Like' k g N (fun a b => a.getLeft? = b.getLeft?)
    (earlyM (rk key x) task p (lk S K key x l) (hk S K key x h) v r c) (earlyM (rk key y) task p (lk S K key y l) (hk S K key y h) v r c) := by
  induction p with
  | ask z k => exact z.elim
  | done κ => exact fun l h v r c => like_pure rfl
  | fail =>
    intro l h v r c
    simp only [earlyM, ending_twin S K key x y]
    exact fun _ _ _ _ _ _ w u => u.mono fun a => w a.1 a.1 rfl a.2
  | send s f ih =>
    intro l h v r c
    rw [earlyM, earlyM]
    dsimp only
    rw [gather_twin S K key x y, taken_twin S K key x y, parts_twin S K key x y, formed_twin S K key x y]
    refine like_then rfl fun ⟨w, at'⟩ => ?_
    simp only [fails_twin S K key x y, dithers_twin S K key x y, Twin.haudit S K key x y, Twin.dy S K key x y, List.map_map,
      Function.comp_def, hk_snoc, ending_twin S K key x y, Twin.body S K key x y, Twin.word S K key x y, Twin.clear S K key x y,
      Twin.hgives S K key x y, Twin.squared S K key x y, Twin.shown S K key x y]
    generalize (if l.n = 0 then at' else c) = c'
    refine like_ite Iff.rfl (like_pure (by rfl)) (like_ite Iff.rfl (Like'.bind (R := Eq) ?nu ?_) (like_ite Iff.rfl (Like'.bind (like_refl _) ?_)
      (like_ite Iff.rfl (Like'.bind (like_refl _) ?_) (Like'.bind (like_refl _) ?_))))
    case nu =>
      rw [Twin.hgives S K key x y, Twin.body S K key x y, List.map_map, List.map_map, hk_snoc, hk_snoc]
      exact like_nu S K key x y l _
    all_goals
      rintro word _ rfl
      refine (like_up (taking_twin S K key x y l _)).bind ?_
      rintro ⟨a, e⟩ ⟨b, e'⟩ ⟨⟨u, h1, h2⟩, h3⟩
      dsimp only at h1 h2 h3 ⊢
      subst h1 h2 h3
      refine like_ite Iff.rfl (like_then rfl fun _ => like_pure (by rfl)) (like_ite Iff.rfl ?_ (ih _ _ _ _ _ _ _))
      exact like_then (by rw [Twin.rounders S K key x y]) fun names => like_ite Iff.rfl (like_pure (by rfl)) (like_then (by rw [Twin.rounders S K key x y]) fun d =>
        like_ite Iff.rfl (like_then rfl fun _ => like_pure (by rfl)) (ih _ _ _ _ _ _ _))
theorem earlyM_twin {task p l h v r c m z ω} {Q : Option (Finding G) → CoordRuns G → St G → Ledger G → Prop}
    (u : GivesM k g N (earlyM (rk key y) task p (lk S K key y l) (hk S K key y h) v r c) m z ω fun e => Q e.getLeft?) :
    GivesM k g N (earlyM (rk key x) task p (lk S K key x l) (hk S K key x h) v r c) m z ω fun e => Q e.getLeft? :=
  wx_iff.2 (earlyM_like S K key x y task p l h v r c m z ω ∅ (fun e m z ω _ => Q e.getLeft? m z ω) (fun e m z ω _ => Q e.getLeft? m z ω)
    (fun _ _ e _ _ _ _ w => e ▸ w) (wx_iff.1 u))
end MoulinHelped.ByteBlame.Road.Gate.Empty
