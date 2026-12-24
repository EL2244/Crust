import Refine.GyreHelpedBatch.Proof.Play.Hashed.CodeSign
/-! # The three rounds: the steps -/
noncomputable section
namespace Refine.GyreHelpedBatch.Play.Hashed
open Aeneas Aeneas.Std Result Rust Classical Finset Function Common _root_.GyreHelped _root_.GyreHelped.Engine
open Refine.GyreHelped hiding State Ask Log Links game Carries Unforgeable Forger Request Name Stage Point Inp Query Table chance liftCost Lifts look chain Names signers act UnforgeableRO
open gyre_helped hiding Ext
open gyre_helped.wire (Abort)
open List (ofFn)
open Polynomial hiding X
attribute [-simp] List.ofFn_succ
variable {c : Scene} {D : Lot c} {ω : Table c.p lock} {k k' : Notes c} {t t' : Trace c} {τ : Bool} {B B' : Back c}
  {i : Fin c.N} {r : Run c.p} {z : Holder c}
theorem sign_pure {α : Type} {a b : α} (h : (pure a : Host c α) = pure b) : a = b := Prog.ret.inj h
/-- The record after a move that is no join. -/
theorem sign_moved {w mv u t₁ a d n S st held} {X : Oracle c.p lock → Prop} (M : Mirror D ω k t B) (hz : k.signers i r = some z) (H : HeldOk D k B.s i r (n, S, st) a d)
    (g : Go D.u τ (back ω w mv B) t₁ (u, B') t') (ek : k' = { k.put i r { z with held := held } with seen := k'.seen }) (eC : B'.C = B.C)
    (stay : ∀ x, ¬ X x → B'.T x = B.T x) (hX : ∀ x, X x → (∃ y, x = .pad1 y) ∨ (∃ y, x = .pad2 y) ∨ (∃ y, x = .pad3 y) ∨ ∃ y, x = .g y)
    (tc : Touch (· = a) i B.s B'.s) (keys : B'.s.keys = B.s.keys ∧ B'.s.born = B.s.born ∧ B'.s.accepted = B.s.accepted)
    (hd : (∀ h ∈ held, ∃ a d, HeldOk D k' B'.s i r h a d) ∧ (held.map (·.1)).Nodup) :
    SignMoved D i r z { z with held := held } (· = a) k k' B B' :=
  ⟨hz, ek, ⟨rfl, rfl⟩, eC, (back_under g).1, fun _ _ _ _ => stay _ fun h => by simpa using hX _ h, fun _ => stay _ fun h => by simpa using hX _ h,
    tc, fun _ e => e ▸ H.named.2.1, keys, (M.solid.back g).2, hd⟩

theorem sign_one' [Wide] (D : Lot c) (i : Fin c.N) (r : Run c.p) (msg b : Bytes) (p) : Step D (.inl ⟨.round1 i r msg b, p⟩) := by
  intro τ ω k B t v k' B' t' M go nb
  obtain ⟨t₁, t₂, -, g, -⟩ := go_step go
  have still := sign_still' M go nb
  suffices SignEnd D ω τ k B k' t' B' v _ from ⟨this.1, fun a s _ st y X e => .inr (sign_pure e ▸ this.2 a s st X)⟩
  refine sign_enter M still g fun z hz ⟨hm, hb⟩ g => ?_
  have hc := calls_one (key := D.key) (ω := ω) (i := i) (r := r) hm hb
  unfold round1 at g
  rcases e1 : read request1 b with _ | ⟨n, named⟩ <;> rw [e1] at g <;> simp only [] at g
  · exact sign_refused hc M hz still (fun _ _ => rfl) g fun _ sp _ => by simp only [Signer.round1, e1]
  by_cases ne : named ≠ msg
  · rw [if_pos ne] at g
    exact sign_refused hc M hz still (fun _ _ => rfl) g fun _ sp _ => by simp only [Signer.round1, e1, if_pos ne]
  rw [if_neg ne] at g
  obtain rfl : named = msg := not_not.1 ne
  have step (hno : ∀ S, z.held[z.place n]? ≠ some (n, S, .held)) pk (sp : Signer (c.setting r pk))
      (f : List.Forall₂ (SignSame D k B.s B.T i r) sp.held z.held) : sp.round1 D.O named b = (.error .Step, sp) := by
    rcases sign_find' f n with ⟨e, -⟩ | ⟨u, ⟨n', S, st⟩, e, e', -⟩
    · simp only [Signer.round1, e1, e, ne_eq, not_true, if_false]
    · obtain rfl : n' = n := place_named e'
      cases st
      · exact absurd e' (hno S)
      all_goals simp only [Signer.round1, e1, e, ne_eq, not_true, if_false]
  rcases e2 : z.held[z.place n]? with _ | ⟨n', S, st⟩
  · rw [e2] at g; exact sign_refused hc M hz still (fun _ _ => rfl) g (step fun S => by simp [e2])
  obtain rfl : n' = n := place_named e2
  obtain ⟨a, dd, e3, H⟩ := sign_held' M hz e2
  rw [e2, e3] at g
  cases st
  rotate_left
  · exact sign_refused hc M hz still (fun _ _ => rfl) g (step fun S => by simp [e2])
  · exact sign_refused hc M hz still (fun _ _ => rfl) g (step fun S => by simp [e2])
  obtain ⟨u, t₃, g1, ek, rfl⟩ := sign_forward g
  have G := M.good _ (.refl _)
  obtain ⟨hi, -, -, held, nd⟩ := G.signers.ok i r z hz
  obtain ⟨-, -, -, -, -, sb⟩ := sign_num_step M go nb
  obtain ⟨eC, g2⟩ := (go_back rfl rfl).1 g1
  obtain ⟨le, un⟩ := cached_under g2
  obtain ⟨stay, fill⟩ := sign_stay le (H.cached G.labels hi) (sign_fill sign_asks_one g2)
  obtain ⟨nm, tk, -⟩ := H.took
  obtain ⟨u₁, q, rfl, es⟩ := sign_one (g := 0) (ω := tableOf ω B.C) tk H.pub hi H.stage.1 un
  have tc : Touch (· = a) i B.s B'.s := es ▸ ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, fun _ _ ne => ⟨sign_update _ _ _ _ ne, rfl, rfl⟩⟩
  have H' : HeldOk D k' B'.s i r (n', S, .first named) a dd := by
    have := H.frame (s' := B.s) sb List.prefix_rfl ⟨rfl, rfl, rfl⟩
    rw [es]; exact ⟨this.named, this.mine, this.took, this.pub, by simp [Stage.msg], this.stage.2⟩
  have m := sign_moved M hz H g1 ek eC stay (fun _ h => .inl ⟨_, h⟩) tc (by rw [es]; exact ⟨rfl, rfl, rfl⟩)
    (sign_set' held nd e2 H tc sb G.labels H')
  refine ⟨m.mirror M go nb, fun tt sd st X => ?_⟩
  subst tt
  have pads : PadsOk D k' B'.T := by
    have o := X.pads.frame (T' := B.T) sb ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
    refine ⟨fun a' msg' w e => ?_, fun a' m' e' w e => o.two a' m' e' w (by rw [← e]; exact (stay _ (by intro h; cases h)).symm), fun y w e => o.three y w (by rw [← e]; exact (stay _ (by intro h; cases h)).symm),
      fun y w e => o.lock y w (by rw [← e]; exact (stay _ (by intro h; cases h)).symm)⟩
    rcases fill _ _ e with e | ⟨e', t₄, t₅, g3⟩
    · exact o.one a' msg' w e
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Oracle.pad1.inj e')
    simp only [whereOf, e1, Where.raw] at g3
    obtain ⟨d, t₆, g4, g5⟩ := go_bind.1 g3
    obtain rfl := sign_linkAt g4
    refine ⟨n', S, H'.named.2.2, fun x y lt hx hy => ?_⟩
    rw [sign_pairs g5 x y lt hx hy, sign_pad sd lt (mem_sdiff.1 hx).2 (mem_sdiff.1 hy).2, H.named.2.1]; rfl
  refine m.coded hc M sb X pads (fun x => ⟨(i, r, n', named) :: st.answered, rfl, ?_⟩) fun share pk sp hk ky f => ?_
  · refine ⟨(X.logs.frame (s' := { B'.s with msg1 := B.s.msg1 }) sb (by rw [es]) rfl (fun _ h => h) fun _ h => h).taken, fun a' j m' e => ?_⟩
    by_cases o : j ≠ i ∨ ¬ a' = a
    · obtain ⟨n₁, S₁, f1, f2⟩ := X.logs.answered a' j m' ((tc.rest a' j o).1 ▸ e)
      exact ⟨n₁, S₁, f1.mono sb, List.mem_cons_of_mem _ f2⟩
    · obtain ⟨rfl, rfl⟩ : j = i ∧ a' = a := by simpa using o
      obtain rfl : named = m' := Option.some.inj (H'.stage.1.symm.trans e)
      exact ⟨n', S, H'.named.2.2, H.named.2.1 ▸ List.mem_cons_self⟩
  obtain ⟨u', f1, f2⟩ := sign_found' f e2
  obtain rfl : u'.id = n' := f2.1
  obtain rfl : u'.S = S := f2.2.1
  obtain ⟨n₁, S₁, nm₁, hu⟩ := pads.one a named u₁ q
  rw [H.named.2.1] at hu
  obtain ⟨rfl, -⟩ := NameOf.unique ((m.mirror M go nb).good _ (.refl _)).labels H'.named.2.2 nm₁
  rw [round1_ok e1 f1]
  refine ⟨congrArg (fun x => Except.ok (wire (ofFn x))) ?_, _, rfl, ?_⟩
  · have me := ky.1
    rw [sign_named H tk]
    subst me
    exact sign_reply_one (P := c.setting r pk) H.mine hi (f2.2.2.2 _ _ H).2 H.signers.1 (sign_out sd ky _ _ fun _ => @decide_eq_true_iff _ (_))
      (v := fun x y => padOf D r x y (firstLink D.O u'.id named)) (fun x _ _ hx => sign_pair sd ky hi _ x hx) u₁ fun x h1 h2 h3 =>
        hu _ _ (sign_lt h2) (sign_in H hi h1 h3).1 (sign_in H hi h1 h3).2
  · rw [sign_place' f]; exact forall₂_set' (sign_same' held sb f) _ (f2.set H sb)

theorem sign_two' [Wide] (D : Lot c) (i : Fin c.N) (r : Run c.p) (b : Bytes) (p) : Step D (.inl ⟨.round2 i r b, p⟩) := by
  intro τ ω k B t v k' B' t' M go nb
  obtain ⟨t₁, t₂, -, g, -⟩ := go_step go
  have still := sign_still' M go nb
  suffices SignEnd D ω τ k B k' t' B' v _ from ⟨this.1, fun a s _ st y X e => .inr (sign_pure e ▸ this.2 a s st X)⟩
  refine sign_enter M still g fun z hz hb g => ?_
  have hc := calls_two (key := D.key) (ω := ω) (i := i) (r := r) hb
  unfold round2 at g
  rcases e1 : read request2 b with _ | ⟨n, ee⟩ <;> rw [e1] at g <;> simp only [] at g
  · exact sign_refused hc M hz still (fun _ _ => rfl) g fun _ sp _ => by simp only [Signer.round2, e1]
  have step (hno : ∀ S m, z.held[z.place n]? ≠ some (n, S, .first m)) pk (sp : Signer (c.setting r pk))
      (f : List.Forall₂ (SignSame D k B.s B.T i r) sp.held z.held) : sp.round2 D.O b = (.error .Step, sp) := by
    rcases sign_find' f n with ⟨e, -⟩ | ⟨u, ⟨n', S, st⟩, e, e', -⟩
    · simp only [Signer.round2, e1, e]
    · obtain rfl : n' = n := place_named e'
      cases st
      rotate_left
      · exact absurd e' (hno S _)
      all_goals simp only [Signer.round2, e1, e]
  rcases e2 : z.held[z.place n]? with _ | ⟨n', S, st⟩
  · rw [e2] at g; exact sign_refused hc M hz still (fun _ _ => rfl) g (step fun S => by simp [e2])
  obtain rfl : n' = n := place_named e2
  obtain ⟨a, dd, e3, H⟩ := sign_held' M hz e2
  rw [e2, e3] at g
  rcases st with _ | msg | _
  · exact sign_refused hc M hz still (fun _ _ => rfl) g (step fun S => by simp [e2])
  swap
  · exact sign_refused hc M hz still (fun _ _ => rfl) g (step fun S => by simp [e2])
  obtain ⟨u, t₃, g1, ek, rfl⟩ := sign_forward g
  have G := M.good _ (.refl _)
  obtain ⟨hi, hk₀, -, held, nd⟩ := G.signers.ok i r z hz
  obtain ⟨⟨share₀, pk₀⟩, hk₀⟩ := Option.isSome_iff_exists.1 hk₀
  obtain ⟨-, -, -, -, -, sb⟩ := sign_num_step M go nb
  obtain ⟨eC, g2⟩ := (go_back rfl rfl).1 g1
  obtain ⟨le, un⟩ := cached_under g2
  obtain ⟨stay, fill⟩ := sign_stay le (H.cached G.labels hi) (sign_fill (sign_asks_two H.stage.1) g2)
  obtain ⟨nm, tk, -⟩ := H.took
  obtain ⟨u₁, q, rfl, es⟩ := sign_two (g := 0) (r := r) tk H.pub H.stage.1 (H.named.2.1.symm ▸ hk₀) H.stage.2.1 un
  have tc : Touch (· = a) i B.s B'.s := es ▸ ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, fun _ _ ne => ⟨rfl, sign_update _ _ _ _ ne, rfl⟩⟩
  have H' : HeldOk D k' B'.s i r (n', S, .second msg ee) a dd := by
    have := H.frame (s' := B.s) sb List.prefix_rfl ⟨rfl, rfl, rfl⟩
    rw [es]
    exact ⟨this.named, this.mine, this.took, this.pub, this.stage.1, by show update B.s.e2 a _ a i = _; rw [update_self, update_self]; rfl,
      this.stage.2.2⟩
  have m := sign_moved M hz H g1 ek eC stay (fun _ h => .inr (.inl ⟨_, h⟩)) tc (by rw [es]; exact ⟨rfl, rfl, rfl⟩)
    (sign_set' held nd e2 H tc sb G.labels H')
  refine ⟨m.mirror M go nb, fun tt sd st X => ?_⟩
  subst tt
  have pads : PadsOk D k' B'.T := by
    have o := X.pads.frame (T' := B.T) sb ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
    refine ⟨fun a' m' w e => o.one a' m' w (by rw [← e]; exact (stay _ (by intro h; cases h)).symm), fun a' msg' e' w e => ?_,
      fun y w e => o.three y w (by rw [← e]; exact (stay _ (by intro h; cases h)).symm),
      fun y w e => o.lock y w (by rw [← e]; exact (stay _ (by intro h; cases h)).symm)⟩
    rcases fill _ _ e with e | ⟨e', t₄, t₅, g3⟩
    · exact o.two a' msg' _ w e
    cases e'
    simp only [whereOf, e1, hz, e2, Where.raw] at g3
    obtain ⟨d, t₆, g4, g5⟩ := go_bind.1 g3
    obtain rfl := sign_linkAt g4
    refine ⟨n', S, H'.named.2.2, fun x y lt hx hy => ?_⟩
    rw [sign_pairs g5 x y lt hx hy, sign_pad sd lt (mem_sdiff.1 hx).2 (mem_sdiff.1 hy).2, H.named.2.1]; rfl
  refine m.coded hc M sb X pads (fun x => ⟨st.answered, rfl, X.logs.frame sb (by rw [es]) (by rw [es]) (fun _ h => h) fun _ h => h⟩)
    fun share pk sp hk ky f => ?_
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (hk₀.symm.trans hk))
  obtain ⟨u', f1, f2⟩ := sign_found' f e2
  obtain rfl : u'.id = n' := f2.1
  obtain rfl : u'.S = S := f2.2.1
  obtain ⟨n₁, S₁, nm₁, hu⟩ := pads.two a msg ee u₁ q
  rw [H.named.2.1] at hu
  obtain ⟨rfl, -⟩ := NameOf.unique ((m.mirror M go nb).good _ (.refl _)).labels H'.named.2.2 nm₁
  obtain ⟨rfl, fl⟩ := f2.2.2.2 _ _ H
  rw [round2_ok e1 f1]
  refine ⟨congrArg (fun x : Vec 5 Fq × Vec 6 Fq => Except.ok (wire (ofFn x.1 ++ ofFn x.2))) ?_, _, rfl, ?_⟩
  · have me := ky.1
    rw [sign_named H tk]
    subst me
    exact sign_reply_two (P := c.setting r pk₀) H.mine hi fl H.signers.1 (sign_out sd ky _ _ fun _ => @decide_eq_true_iff _ (_))
      (v := fun x y => padOf D r x y (nextLink D.O (firstLink D.O u'.id msg) (ofFn ee))) (fun x _ _ hx => sign_pair sd ky hi _ x hx) u₁
      (fun x h1 h2 h3 => hu _ _ (sign_lt h2) (sign_in H hi h1 h3).1 (sign_in H hi h1 h3).2) _ _ ky.2.1 _ _
  · rw [sign_place' f]; exact forall₂_set' (sign_same' held sb f) _ (f2.set H sb)

theorem sign_third {S : List (Fin c.N)} (h : S.length ≤ 1024) (s : Stream) : Third.flat S (thirdIn S s) = Third.flat S (.of S (flat s)) := by
  refine congrArg₂ (· ++ ·) (congrArg ofFn (Eq.refl fun p : Fin 640 => flat s p)) (List.flatMap_congr fun x hx => ?_)
  have := List.idxOf_lt_length_of_mem hx
  simp only [thirdIn, Third.of, elemsAt, lockPlace, if_pos hx, if_pos (And.intro hx (this.trans_le h))]
theorem sign_three' [Wide] (D : Lot c) (i : Fin c.N) (r : Run c.p) (b : Bytes) (p) : Step D (.inl ⟨.round3 i r b, p⟩) := by
  intro τ ω k B t v k' B' t' M go nb
  obtain ⟨t₁, t₂, -, g, -⟩ := go_step go
  have still := sign_still' M go nb
  suffices SignEnd D ω τ k B k' t' B' v _ from ⟨this.1, fun a s _ st y X e => .inr (sign_pure e ▸ this.2 a s st X)⟩
  refine sign_enter M still g fun z hz hb g => ?_
  have hc := calls_three (key := D.key) (ω := ω) (i := i) (r := r) hb
  unfold round3 at g
  rcases e1 : read request3 b with _ | ⟨n, psi, psi'⟩ <;> rw [e1] at g <;> simp only [] at g
  · exact sign_refused hc M hz still (fun _ _ => rfl) g fun _ sp _ => by simp only [Signer.round3, e1]
  have step (hno : ∀ S m e, z.held[z.place n]? ≠ some (n, S, .second m e)) pk (sp : Signer (c.setting r pk))
      (f : List.Forall₂ (SignSame D k B.s B.T i r) sp.held z.held) : sp.round3 D.O b = (.error .Step, sp) := by
    rcases sign_find' f n with ⟨e, -⟩ | ⟨u, ⟨n', S, st⟩, e, e', -⟩
    · simp only [Signer.round3, e1, e]
    · obtain rfl : n' = n := place_named e'
      cases st
      rotate_left 2
      · exact absurd e' (hno S _ _)
      all_goals simp only [Signer.round3, e1, e]
  rcases e2 : z.held[z.place n]? with _ | ⟨n', S, st⟩
  · rw [e2] at g; exact sign_refused hc M hz still (fun _ _ => rfl) g (step fun S => by simp [e2])
  obtain rfl : n' = n := place_named e2
  obtain ⟨a, dd, e3, H⟩ := sign_held' M hz e2
  rw [e2, e3] at g
  rcases st with _ | _ | ⟨msg, ee⟩
  · exact sign_refused hc M hz still (fun _ _ => rfl) g (step fun S => by simp [e2])
  · exact sign_refused hc M hz still (fun _ _ => rfl) g (step fun S => by simp [e2])
  obtain ⟨u, t₃, g1, ek, rfl⟩ := sign_forward g
  have G := M.good _ (.refl _)
  obtain ⟨hi, hk₀, -, held, nd⟩ := G.signers.ok i r z hz
  obtain ⟨⟨share₀, pk₀⟩, hk₀⟩ := Option.isSome_iff_exists.1 hk₀
  obtain ⟨-, -, -, -, -, sb⟩ := sign_num_step M go nb
  obtain ⟨eC, sd₀, t₄, g2, seed⟩ := go_third g1
  obtain ⟨le, un⟩ := cached_under g2
  obtain ⟨stay, fill⟩ := sign_stay le (H.cached G.labels hi) (sign_fill (sign_asks_three H.stage.1 H.stage.2.1) g2)
  obtain ⟨nm, tk, -⟩ := H.took
  obtain ⟨es, res⟩ := sign_three (r := r) tk H.pub H.stage.1 (H.named.2.1.symm ▸ hk₀) H.stage.2.1 H.stage.2.2 un
  have tc : Touch (· = a) i B.s B'.s := es ▸ ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, fun _ _ ne => ⟨rfl, rfl, sign_update _ _ _ _ ne⟩⟩
  have m := sign_moved M hz H g1 ek eC stay (fun _ h => .inr (.inr (h.imp (⟨_, ·⟩) (⟨_, ·⟩)))) tc (by rw [es]; exact ⟨rfl, rfl, rfl⟩)
    (sign_drop' held nd e2 H tc sb G.labels)
  refine ⟨m.mirror M go nb, fun tt sd st X => ?_⟩
  subst tt
  have nam := H.named.2.2.mono sb
  have pads : PadsOk D k' B'.T := by
    have o := X.pads.frame (T' := B.T) sb ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
    refine ⟨fun a' m' w e => o.one a' m' w (by rw [← e]; exact (stay _ (by rintro (h | h) <;> cases h)).symm),
      fun a' m' e' w e => o.two a' m' e' w (by rw [← e]; exact (stay _ (by rintro (h | h) <;> cases h)).symm), fun y w e => ?_, fun y w e => ?_⟩
    · rcases fill _ _ e with e | ⟨e' | e', t₅, t₆, g3⟩
      · exact o.three y w e
      swap; · cases e'
      cases e'
      simp only [whereOf, e1, hz, e2, Where.raw] at g3
      obtain ⟨d, t₇, g4, g5⟩ := go_bind.1 g3
      obtain rfl := sign_linkAt g4
      refine ⟨n', S, nam, fun x y lt hx hy => ?_⟩
      rw [sign_pairs g5 x y lt hx hy, sign_third H.signers.2, sign_pad sd lt (mem_sdiff.1 hx).2 (mem_sdiff.1 hy).2, H.named.2.1]; rfl
    · rcases fill _ _ e with e | ⟨e' | e', t₅, t₆, g3⟩
      · exact o.lock y w e
      · cases e'
      cases e'
      simp only [whereOf, e1, hz, e2, Where.raw] at g3
      obtain ⟨d, t₇, g4, g5⟩ := go_bind.1 g3
      obtain ⟨d', g6, rfl⟩ := go_map.1 g4
      obtain rfl := sign_linkAt g6
      exact ⟨n', S, nam, sign_front g5⟩
  refine m.coded hc M sb X pads (fun x => ⟨st.answered, rfl, X.logs.frame sb (by rw [es]) (by rw [es]) (fun _ h => h) fun _ h => h⟩)
    fun share pk sp hk ky f => ?_
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (hk₀.symm.trans hk))
  obtain ⟨u', f1, f2⟩ := sign_found' f e2
  obtain rfl : u'.id = n' := f2.1
  obtain rfl : u'.S = S := f2.2.1
  obtain ⟨rfl, fl⟩ := f2.2.2.2 _ _ H
  rw [round3_ok e1 f1]
  refine ⟨?_, _, rfl, by rw [sign_place' f]; exact sign_erase (sign_same' held sb f) _⟩
  split at res
  swap
  · rename_i pass
    subst res
    exact if_neg pass
  rename_i pass
  obtain ⟨GG, u₁, q0, q, rfl⟩ := res
  have lb := ((m.mirror M go nb).good _ (.refl _)).labels
  obtain ⟨n₁, S₁, nm₁, hu⟩ := pads.three _ u₁ q
  rw [show _ = r from H.named.2.1] at hu
  obtain ⟨rfl, rfl⟩ := NameOf.unique lb nam nm₁
  obtain ⟨n₂, S₂, nm₂, rfl⟩ := pads.lock _ GG q0
  obtain ⟨rfl, -⟩ := NameOf.unique lb nam nm₂
  obtain ⟨-, d, t₅, y, t₆, g3, g4, es', -⟩ := seed.resolve_right fun h => h.1 (sign_goes un)
  simp only [whereOf, e1, hz, e2] at g3 g4
  obtain rfl := sign_linkAt g3
  have me := ky.1
  have eg : sp.key.seed D.O (signLink D.O u'.id msg [ofFn psi ++ ofFn psi', ofFn ee]) = sd₀ := by
    rw [es', (go_fresh.1 g4).1 rfl, sign_seed sd hi, HolderKey.seed, ky.2.2.2.1, me]
  refine (if_pos pass).trans (congrArg (fun x => Except.ok (wire x)) ?_)
  rw [sign_named H tk]
  erw [eg]
  rw [ky.2.2.1, tableOf_key, H.named.2.1]
  subst me
  exact sign_reply_three (P := c.setting r pk₀) H.mine hi fl H.signers.1 (sign_out sd ky _ _ fun _ => @decide_eq_true_iff _ (_))
    (v := fun x y => padOf D r x y (signLink D.O u'.id msg [ofFn psi ++ ofFn psi', ofFn ee])) (fun x _ _ hx => sign_pair sd ky hi _ x hx) u₁
    (fun x h1 h2 h3 => hu _ _ (sign_lt h2) (sign_in H hi h1 h3).1 (sign_in H hi h1 h3).2) _ _ ky.2.1 _ _ _ _ _ _
end Refine.GyreHelpedBatch.Play.Hashed
