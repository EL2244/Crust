import Frm.KeyStd
namespace Frm.Key
open Skel Skel.Prog Skel.Dist Comp Classical Frm.Std
variable {Pt Pb L X O A C A' C' α : Type}

theorem run_inv {σ Q Y : Type} {st : Step σ Q Y} (I : σ → Prop) (h : ∀ s q, I s → ∀ r, (st s q).Supp r → I r.2) (T : Prog Q Y α) :
    ∀ s, I s → ∀ r, (T.run st s).Supp r → I r.2 := by
  induction T with
  | ret x => intro s i r m; rw [supp_pure m]; exact i
  | ask q k ih => intro s i r m; obtain ⟨y, a, b⟩ := supp_bind m; exact ih _ _ (h s q i y a) r b
  | coin d k ih => intro s i r m; obtain ⟨y, _, b⟩ := supp_bind m; exact ih _ _ i r b
theorem net_cache (B : BoxPar Pt X O) (S : Src Pt Pb X A C) (b : BSt Pt Pb L X O) (s : S.σ) (q) (r)
    (m : (wrap (box B).net S.hon (b, s) q).Supp r) : r.2.1.c = b.c ∧ r.2.2 = s := by
  obtain ⟨y, a, rfl⟩ := supp_map m
  cases q with
  | log => rw [supp_pure a]; exact ⟨rfl, rfl⟩
  | allow i r => simp only [box] at a; split at a <;> (rw [supp_pure a]; exact ⟨rfl, rfl⟩)

/-- P calls the adversary's interface only and names a value y. After T, party i reads the key and gets the value of r. -/
noncomputable def guess (P : Prog A C O) (T : Prog (BH Pt L X O ⊕ A) (BB Pb O ⊕ C) Unit) (i : Pt) (r : Req Pt L X O) :
    Prog (BH Pt L X O ⊕ A) (BB Pb O ⊕ C) Bool :=
  (inR P).bind fun y => T.bind fun _ => .ask (.inl (.info i 0)) fun a => match a with
    | .inl (.pub (some _)) => .ask (.inl (.get i r)) fun a => .ret (match a with | .inl (.val (some v)) => decide (v = y) | _ => false)
    | _ => .ret false

variable (B : BoxPar Pt X O) (gen : Dist X) (p : Pb) (E : Dist X) (mk : List Pt → Pb) (n : Nat)
/-- The standard source whose public data and slots do not depend on the key. -/
noncomputable abbrev hidden : Src Pt Pb X (SA Pt) (Pb ⊕ Bool) := stdSrc gen (fun _ => p) (fun _ => E) mk n
abbrev HSt (Pt Pb L X O : Type) := BSt Pt Pb L X O × SSt Pt X
def setK (k : X) (s : HSt Pt Pb L X O) : HSt Pt Pb L X O := (s.1, { s.2 with k := k })
noncomputable def hA : Step (HSt Pt Pb L X O) (BN Pt L X O ⊕ SA Pt) (BD Pt L X O ⊕ (Pb ⊕ Bool)) := ((box B).on (hidden gen p E mk n)).adv
noncomputable def hH : Step (HSt Pt Pb L X O) (BH Pt L X O) (BB Pb O) := ((box B).on (hidden gen p E mk n)).hon
theorem hA_net (b : BSt Pt Pb L X O) (s q G) : (hA B gen p E mk n (b, s) (.inl q)).E G =
    (boxN B (hidden gen p E mk n).hon (b, s) q).E fun r => G (.inl r.1, r.2) := E_map _ _ _
theorem hA_src (b : BSt Pt Pb L X O) (s q G) : (hA B gen p E mk n (b, s) (.inr q)).E G =
    ((hidden gen p E mk n).adv s q).E fun r => G (.inr r.1, (b, r.2)) := E_map _ _ _
theorem adv_setK (k : X) (s : HSt Pt Pb L X O) (q G) :
    (hA B gen p E mk n (setK k s) q).E G = (hA B gen p E mk n s q).E fun r => G (r.1, setK k r.2) := by
  obtain ⟨b, s⟩ := s
  rcases q with (_ | ⟨i, r⟩) | (_ | i | ⟨g, W⟩ | ⟨g, i⟩) <;> simp only [setK, hA_net, hA_src]
  · exact (box_log ..).trans (by symm; exact box_log B (hidden gen p E mk n).hon b s _)
  · exact (box_allow ..).trans (by symm; exact box_allow B (hidden gen p E mk n).hon b s i r _)
  · exact (E_pure _ _).trans (E_pure _ _).symm
  · exact (E_pure _ _).trans (E_pure _ _).symm
  · unfold hidden stdSrc; dsimp only; split <;> simp
  · unfold hidden stdSrc; dsimp only; split <;> simp

def Held (p : Pb) (k : X) (c : Cache Pb X) (s : SSt Pt X) : Prop := s.k = k ∧ (c 0 = none ∨ c 0 = some (p, k))
theorem read_held {k : X} {c : Cache Pb X} {s : SSt Pt X} (h : Held p k c s) (i g r)
    (m : ((read1 c i g).run (hidden gen p E mk n).hon s).Supp r) :
    Held p k r.1.2 r.2 ∧ (g = 0 → r.1.1.isSome → r.1.2 0 = some (p, k)) := by
  obtain ⟨y, a, m⟩ := supp_bind m
  rw [supp_pure a] at m
  obtain ⟨rfl, h⟩ := h
  cases g with
  | zero =>
    dsimp only at m; split at m
    · next x e =>
      split at e <;> cases e
      rw [supp_pure m]; exact ⟨⟨rfl, .inr (keep0 h)⟩, fun _ _ => keep0 h⟩
    · rw [supp_pure m]; exact ⟨⟨rfl, h⟩, fun _ x => nomatch x⟩
  | succ g =>
    dsimp only at m; split at m
    · rw [supp_pure m]; exact ⟨⟨rfl, by dsimp only; rw [Lss.keep_ne _ _ (by omega)]; exact h⟩, nofun⟩
    · rw [supp_pure m]; exact ⟨⟨rfl, h⟩, nofun⟩
theorem readAll_held {k : X} (i : Pt) (l : List Nat) : ∀ {c : Cache Pb X} {s : SSt Pt X}, Held p k c s → ∀ r,
    ((readAll i l c).run (hidden gen p E mk n).hon s).Supp r → Held p k r.1.2 r.2 := by
  induction l with
  | nil => intro c s h r m; rw [supp_pure m]; exact h
  | cons g l ih =>
    intro c s h r m
    obtain ⟨y, a, m⟩ := supp_run_bind m
    have := (read_held gen p E mk n h i g y a).1
    split at m
    · exact ih this r m
    · rw [supp_pure m]; exact this
theorem supp_run_map {σ Q Y β : Type} {st : Step σ Q Y} {T : Prog Q Y α} {f : α → β} {s r}
    (m : ((T.map f).run st s).Supp r) : ∃ y, (T.run st s).Supp y ∧ r = (f y.1, y.2) :=
  let ⟨y, a, b⟩ := supp_run_bind m; ⟨y, a, supp_pure b⟩
theorem hon_held {k : X} (s : HSt Pt Pb L X O) (q) (h : Held p k s.1.c s.2) (r) (m : (hH B gen p E mk n s q).Supp r) :
    Held p k r.2.1.c r.2.2 := by
  obtain ⟨y, a, rfl⟩ := supp_map m
  cases q with
  | info i g => obtain ⟨z, c, rfl⟩ := supp_run_map a; exact (read_held gen p E mk n h i g z c).1
  | opn i r =>
    simp only [box] at a; split at a
    · obtain ⟨z, c, rfl⟩ := supp_run_map a; exact readAll_held gen p E mk n i _ h z c
    · rw [supp_pure a]; exact h
  | get i r => rw [supp_pure a]; exact h
theorem adv_held {k : X} (s : HSt Pt Pb L X O) (q) (h : Held p k s.1.c s.2) (r) (m : (hA B gen p E mk n s q).Supp r) :
    Held p k r.2.1.c r.2.2 := by
  obtain ⟨b, s⟩ := s
  rcases q with q | q
  · obtain ⟨y, a, rfl⟩ := supp_map m
    obtain ⟨u, v⟩ := net_cache B _ b s q y a
    dsimp only; rw [u, v]; exact h
  · obtain ⟨y, a, rfl⟩ := supp_map m
    cases q <;> (unfold hidden stdSrc at a; dsimp only at a)
    · rw [supp_pure a]; exact h
    · rw [supp_pure a]; exact h
    · split at a
      · obtain ⟨x, _, rfl⟩ := supp_map a; exact h
      · rw [supp_pure a]; exact h
    · split at a <;> (rw [supp_pure a]; exact h)

attribute [local irreducible] Dist.bind
/-- **F_open hides the key until an honest party opens it.** On any MPC layer for the source with a hidden key, a value named
before the first honest call equals f x with probability at most β + δ, where β bounds the probability of each value of f x. -/
theorem guess_le {δ β : Rat} {R : Res (BH Pt L X O) (BB Pb O) A' C'} {σ} (h : Realizes δ R σ ((box B).on (hidden gen p E mk n)))
    {f : X → O} (hβ : ∀ y, gen.Pr (fun k => decide (f k = y)) ≤ β) (P : Prog A' C' O) (T) (i : Pt) {r : Req Pt L X O}
    (hr : r.fn = fun v => f (v 0)) : Ev.pr R (guess P T i r) ≤ β + δ := by
  have β0 : 0 ≤ β := Rat.le_trans (E_nonneg _ fun _ => ind_nonneg _) (hβ (f B.x0))
  refine Rat.le_trans (h _ _ _ Ev.test_id) (Rat.add_le_add_right.2 ?_)
  let I := σ.on ((box (L := L) B).on (hidden gen p E mk n))
  let ok : X → I.σ → Prop := fun k s => Held p k s.2.1.c s.2.2
  have ad : ∀ k s q, ok k s → ∀ r, (I.adv s q).Supp r → ok k r.2 := fun k s q o r m => by
    obtain ⟨y, a, rfl⟩ := supp_map m
    exact run_inv (fun s => Held p k s.1.c s.2) (fun s q o => adv_held B gen p E mk n s q o) _ _ o y a
  have ho : ∀ k s q, ok k s → ∀ r, (I.hon s q).Supp r → ok k r.2 := fun k s q o r m => by
    obtain ⟨y, a, rfl⟩ := supp_map m; exact hon_held B gen p E mk n _ q o y a
  have sy : ∀ k s q, ok k s → ∀ r, (I.sys.step s q).Supp r → ok k r.2 := fun k s q o r m => by
    cases q <;> obtain ⟨y, a, rfl⟩ := supp_map m
    · exact ho k s _ o y a
    · exact ad k s _ o y a
  let s0 : HSt Pt Pb L X O := (⟨fun _ => none, [], []⟩, { k := B.x0 })
  have one : ∀ k, (((guess P T i r).run I.sys.step (σ.t0, setK k s0)).E fun x => ind (id x.1)) ≤
      (P.run I.adv (σ.t0, s0)).E fun y => ind (decide (f k = y.1)) := fun k => by
    have mv : ∀ G, (P.run I.adv (σ.t0, setK k s0)).E G = (P.run I.adv (σ.t0, s0)).E fun y => G (y.1, (y.2.1, setK k y.2.2)) :=
      Prog.run_map (st := I.adv) (st' := I.adv) (fun s => (s.1, setK k s.2)) (fun s q G => (E_wrap _ _ _ _ _ _).trans
        ((Prog.run_map (setK k) (adv_setK B gen p E mk n k) _ s.2 _).trans (E_wrap σ.step _ s.1 s.2 q fun r => G (r.1, (r.2.1, setK k r.2.2))).symm)) P (σ.t0, s0)
    refine le2 ((E_run_bind _ _ _ _ _).trans (run_inR I _ _ _)) (mv fun y => ind (decide (f k = y.1))).symm (E_mono_supp fun y a => ?_)
    have o := run_inv (ok k) (ad k) P (σ.t0, setK k s0) ⟨rfl, .inl rfl⟩ y a
    rw [E_run_bind]
    refine E_le_const _ (ind_nonneg _) fun z c => ?_
    have o := run_inv (ok k) (sy k) T _ o z c
    obtain ⟨_, t, b, s⟩ := z
    refine le2 ((E_ask _ _ _ _ _).trans ((E_map2 _ _ _ _).trans (box_info B _ b s i 0 _))) rfl ?_
    refine E_le_const _ (ind_nonneg _) fun x m => ?_
    have e := (read_held gen p E mk n o i 0 x m).2 rfl
    obtain ⟨⟨_ | q, c⟩, s'⟩ := x
    · exact le2 (E_ret _ _ _ _) rfl (ind_nonneg _)
    · refine le2 ((E_ask _ _ _ _ _).trans ((E_map2 _ _ _ _).trans ((box_get B _ _ s' i r _).trans (E_ret _ _ _ _)))) rfl ?_
      have e : c 0 = some (p, k) := e rfl
      by_cases w : (i, r) ∈ b.allowed
      · simp only [w, if_true, hr, Cache.val, e, id, Option.map_some, Option.getD_some]; exact Rat.le_refl
      · simp only [w, if_false]; exact ind_nonneg _
  refine le2 ((E_out _ _ _).trans ((E_map2 _ _ _ _).trans (E_map (fun k : X => ({ k := k } : SSt Pt X)) gen _))) rfl ?_
  refine Rat.le_trans (E_mono _ one) ?_
  rw [E_comm]
  exact E_le_const _ β0 fun y _ => hβ y.1
end Frm.Key
