import Rime.Proof.Shake.ForgeInv
open Rime.Model
noncomputable section
namespace Rime.Shake.Forge
open Classical Function Shared.Games Shared.GamesRime Common Rime.Keygen Rime.Keygen.Shell
variable {ρ : Row} {σ α β VK Z : Type} {W₀ : World ρ.n} {lab : Key ↪ VK} {V : Z → Type}
variable {C : Whole.Coding (Tm W₀ lab σ)} {S : Coded C.L VK σ} {use : Bool} (i : HonestParty (Gm W₀ lab σ)) (g : (z : Hash) → Ans C.L z)
variable (ok : (z : Z) → V z → Prop) (h : (c : ((Hash ⊕ Model.Move ρ (marked W₀ lab σ)) ⊕ Want ρ.n) ⊕ _root_.Empty) → Listed C use →
  Prog Z V (Two (Mid ρ (marked W₀ lab σ) σ C.L) Nothing c × Listed C use))
structure Hosts : Prop where
  hash : ∀ z t, Ends ok (h (.inl (.inl (.inl z))) t) fun r => r.1 = g z ∧ r.2 = t
  move : ∀ y t, Ends ok (h (.inl (.inl (.inr y))) t) fun r =>
    Holds (brings y) (now t) (now r.2) ∧ Moved (now t).2 y r.1 (now r.2).2 ∧ r.2.2 = t.2
  want : ∀ j y rnd t, Ends ok (h (.inl (.inr (j, y, rnd))) t) fun r => Asked (i := i) j y t r.2
variable {i g ok h} (H : Hosts i g ok h)
include H
theorem Hosts.hashed {p : Code C.L α} {P : α → Prop} (e : Ends (At g) p P) (t) :
    Ends ok ((Shake.hashed p).serve h t) fun r => P r.1 ∧ r.2 = t := by
  induction p with
  | ret a => exact ⟨e, rfl⟩
  | draw q k ih => exact fun b => ih b (e b)
  | ask z k ih => exact (H.hash z t).bind fun r u => by obtain ⟨a, s⟩ := r; obtain ⟨rfl, rfl⟩ := u; exact ih _ (e _ rfl)
omit H in
theorem serve_then {Q τ : Type} {R : Q → Type} {h : (x : Q) → τ → Prog Z V (R x × τ)} {p : Prog Q R α} {f : α → Prog Q R β} {t : τ}
    {P : α × τ → Prop} {E : β × τ → Prop} (e : Ends ok (p.serve h t) P) (e' : ∀ r, P r → Ends ok ((f r.1).serve h r.2) E) :
    Ends ok ((p >>= f).serve h t) E := (Law.serve_bind (p := p) ..).symm ▸ e.bind e'
omit H in
theorem Inv.move {n} {t t' : Listed C use} (v : Inv S i g n t) {b} (u : Holds b (now t) (now t')) (e : t'.2 = t.2)
    (fine : ∀ mr ∈ b i.1, Fine S i g t mr) (s : partiesOf (now t').2 = partiesOf (now t).2) : Inv S i g n t' :=
  ⟨v.core.move u e fine, v.seats.trans s.symm, e ▸ v.key, e ▸ v.params, fun _ _ _ _ m => u.kept.grow (v.waits _ _ _ _ m)⟩
omit H in
theorem Inv.want {n} {t t' : Listed C use} (v : Inv S i g n t) {j y} (u : Asked (i := i) j y t t') (f : (now t).2.2.forged = none)
    (m : (j, y) ∈ (now t).2.2.signed) : Inv S i g n t' ∧ now t' = now t := by
  have e : now t' = now t := congrArg (fun s : Held C use => nowOf C use s.2) u.1
  exact ⟨⟨v.core.want u f m, e ▸ v.seats, u.2.1 ▸ v.key, u.2.1 ▸ v.params, e ▸ v.waits⟩, e⟩
omit H in
theorem Inv.set {n} {t : Listed C use} (v : Inv S i g n t) {m j st st'} (e : n.runs[m]? = some (j, st))
    (w : ∀ a s mr, st' = .wait a s mr → (j, mr.1.1) ∈ (now t).2.2.signed) : Inv S i g { n with runs := n.runs.set m (j, st') } t :=
  ⟨v.core, (parties_set e).trans v.seats, v.key, v.params, fun k a s mr u => by
    rcases List.mem_or_eq_of_mem_set u with u | u
    · exact v.waits _ _ _ _ u
    · cases u; exact w _ _ _ rfl⟩
theorem Hosts.settle {n} {t : Listed C use} (v : Inv S i g n t) {m j st} (e : n.runs[m]? = some (j, st)) (r) (o)
    (u : ∀ y ∈ o, ∀ mr ∈ marked? y, (now t).2.2.forged = none ∧ (j, mr.1.1) ∈ (now t).2.2.signed) :
    Ends ok ((Shake.settle C j r o).serve h t) fun y => Inv S i g { n with runs := n.runs.set m (j, y.1.2) } y.2 := by
  rcases o with _ | y
  · exact v.set e nofun
  cases y with
  | two x =>
    obtain ⟨f, c⟩ := u _ rfl x.2 rfl
    refine (H.want j x.2.1.1 x.2.1.2 t).bind fun y a => ?_
    obtain ⟨v', e'⟩ := v.want a f c
    refine v'.set e fun _ _ mr w => ?_
    dsimp only at w
    split at w
    · cases w; exact e' ▸ c
    · cases w
  | certification vw pub x =>
    obtain ⟨f, c⟩ := u _ rfl x.2 rfl
    exact (H.want j x.2.1.1 x.2.1.2 t).bind fun y a => (v.want a f c).1.set e nofun
  | _ => exact v.set e nofun
theorem Hosts.relay (plain : ∀ vk c m s, Drawless (S.verify vk c m s)) (y) {n} {t : Listed C use} (v : Inv S i g n t) :
    Ends ok ((Shake.relay C S y n).serve h t) fun r => Inv S i g r.1.2 r.2 := by
  cases y with
  | name p =>
    refine (H.move (.name p) t).bind fun r u => ?_
    have v' := v.move u.1 u.2.2 nofun u.2.1
    show Inv S i g (ite _ _ _) r.2
    split_ifs with c
    · exact ⟨v'.core, v'.seats, v'.key, fun q e => Option.some.inj e ▸ Option.some.inj ((c.2.2.2 i.1 i.2).symm.trans v'.key), v'.waits⟩
    · exact v'
  | start j =>
    refine (H.move (.start j) t).bind fun r u => ?_
    have c := v.core.move u.1 u.2.2 nofun
    have s : partiesOf (now r.2).2 = ite _ _ _ := u.2.1
    have w : ∀ j e s mr, (j, .wait e s mr) ∈ n.runs → (j, mr.1.1) ∈ (now r.2).2.2.signed := fun _ _ _ _ m => u.1.kept.grow (v.waits _ _ _ _ m)
    show Inv S i g (ite _ _ _) r.2
    by_cases d : Option.isSome r.1 = true
    · rw [if_pos d] at s ⊢
      refine ⟨c, by rw [s, ← v.seats]; simp, u.2.2 ▸ v.key, u.2.2 ▸ v.params, fun k e s mr m => ?_⟩
      exact (List.mem_append.1 m).elim (w _ _ _ _) fun m => nomatch List.mem_singleton.1 m
    · rw [if_neg d] at s ⊢
      exact ⟨c, v.seats.trans s.symm, u.2.2 ▸ v.key, u.2.2 ▸ v.params, w⟩
  | deliver m r =>
    rw [Shake.relay]
    split
    · rename_i p j st hp e
      split_ifs
      · exact v
      refine serve_then (H.hashed (reply_fine plain v hp (List.mem_of_getElem? e) m r) t) fun a u => ?_
      obtain ⟨r', _⟩ := a
      obtain ⟨u, rfl⟩ := u
      refine (H.move (.deliver m r') _).bind fun o w => ?_
      have v' := v.move w.1 w.2.2 u w.2.1.1
      refine serve_then (p := Shake.settle C j r o.1) (H.settle v' e r o.1 fun y a mr b => ?_) fun _ x => x
      obtain ⟨f, k, c, d⟩ := w.2.1.2 y a mr b
      rw [← v.seats, List.getElem?_map, e] at c
      cases c; exact ⟨f, d⟩
    · exact v
  | recover j r =>
    rw [Shake.relay]
    split
    · rename_i p hp
      refine serve_then (H.hashed (rec_real (i := i) plain p r) t) fun a u => ?_
      obtain ⟨r', _⟩ := a
      obtain ⟨u, rfl⟩ := u
      exact (H.move (.recover j r') _).bind fun o w => v.move w.1 w.2.2
        (fun mr e => Option.some.inj e ▸ .inl (v.params p hp ▸ u)) w.2.1
    · exact v
  | ack j gid =>
    refine (H.move (.ack j gid) t).bind fun o w => ?_
    have v' := v.move w.1 w.2.2 nofun w.2.1.1
    obtain ⟨_ | mr, t'⟩ := o
    · exact v'
    · obtain ⟨f, c⟩ := w.2.1.2 mr rfl
      exact (H.want j mr.1.1 mr.1.2 t').bind fun y a => (v'.want a f c).1
  | request m y => exact (H.move (.request m y) t).bind fun o w => v.move w.1 w.2.2 nofun w.2.1
end Rime.Shake.Forge
