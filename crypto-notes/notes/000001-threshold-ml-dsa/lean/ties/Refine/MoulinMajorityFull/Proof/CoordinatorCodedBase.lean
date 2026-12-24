import Refine.MoulinMajorityFull.Proof.CoordinatorCodeSpec
open MoulinMajority MoulinMajority.ByteBlame
noncomputable section
namespace Refine.MoulinMajorityFull.Coordinator.Cd
open Classical Finset Shared.Games Moulin.Proof Common Aeneas.Std.WP
open Aeneas.Std (Result)
variable {G : Setup} {α β γ δ : Type} {X : Tables}

abbrev Stops (X : Tables) (log : List Point) : Prop := ∃ z ∈ log, Bad X z
def Ends' (Q : α → β → Prop) (x : Except Quit α × ByteBlame.CoordRuns G) (y : Except Quit β × ByteBlame.CoordRuns G) : Prop :=
  x.2 = y.2 ∧ ((∃ a b, x.1 = .ok a ∧ y.1 = .ok b ∧ Q a b) ∨ ∃ e, x.1 = .error e ∧ y.1 = .error e)
def Both (X : Tables) (p : Host G α) (q : Host G β) (Q : α → β → Prop) : Prop := ∀ log s,
  Along X (Stops X) (fun x => x.1 = .error .broke) (fun x => x.1 = .error .other) (fun _ => Ends' Q) log (p.run s) (q.run s)
variable {Q : α → β → Prop} {Q' : γ → δ → Prop}
theorem both_pure {a b} (h : Q a b) : Both X (pure a : Host G α) (pure b) Q := fun _ _ => .ret ⟨rfl, .inl ⟨a, b, rfl, rfl, h⟩⟩
theorem both_throw (e : Quit) : Both X (throw e : Host G α) (throw e) Q := fun _ _ => .ret ⟨rfl, .inr ⟨e, rfl, rfl⟩⟩
theorem both_broke {q : Host G β} : Both X (throw Quit.broke : Host G α) q Q := fun _ _ => .free rfl
theorem both_other {p : Host G α} : Both X p (throw Quit.other : Host G β) Q := fun _ _ => .free' rfl
theorem Both.bind {p : Host G α} {q : Host G β} {f : α → Host G γ} {g : β → Host G δ} (h : Both X p q Q)
    (u : ∀ a b, Q a b → Both X (f a) (g b) Q') : Both X (p >>= f) (q >>= g) Q' := fun log s =>
  Along.bind (h log s) (by
      rintro l ⟨x, s⟩ ⟨y, s'⟩ - ⟨rfl, ⟨a, b, rfl, rfl, hq⟩ | ⟨e, rfl, rfl⟩⟩
      exacts [u a b hq l s, .ret ⟨rfl, .inr ⟨e, rfl, rfl⟩⟩])
    (by rintro ⟨x, s⟩ rfl; exact ⟨_, rfl, rfl⟩) (by rintro ⟨x, s⟩ rfl; exact ⟨_, rfl, rfl⟩)
theorem Both.map {p : Host G α} {q : Host G β} {f : α → γ} {g : β → δ} (h : Both X p q Q) (u : ∀ a b, Q a b → Q' (f a) (g b)) :
    Both X (f <$> p) (g <$> q) Q' := by
  rw [map_eq_pure_bind, map_eq_pure_bind]; exact h.bind fun a b hq => both_pure (u a b hq)
theorem both_refl (p : Host G α) : Both X p p Eq := fun log s => by
  have := Along.bind (f := (.ret : _ → Play G _)) (g := .ret) (E := fun x => x.1 = .error .broke) (E' := fun x => x.1 = .error .other)
    (R' := fun _ => Ends' Eq) (Along.refl (X := X) (Halts := Stops X) (log := log) (p.run s))
    (by rintro l ⟨_ | a, s⟩ _ _ rfl; exacts [.ret ⟨rfl, .inr ⟨_, rfl, rfl⟩⟩, .ret ⟨rfl, .inl ⟨a, a, rfl, rfl, rfl⟩⟩])
    (fun _ h => h.elim) fun _ h => h.elim
  rwa [show (p.run s).bind .ret = p.run s from bind_pure (p.run s)] at this
theorem both_same {p : Host G α} {f : α → Host G γ} {g : α → Host G δ} (u : ∀ a, Both X (f a) (g a) Q') : Both X (p >>= f) (p >>= g) Q' :=
  (both_refl p).bind fun a _ e => e ▸ u a
theorem both_eval {p : ByteBlame.Coordinator G α} {c} {f : α → Host G γ} {g : α → Host G δ} (h : Evals X p c) (u : Both X (f c) (g c) Q') :
    Both X (game p >>= f) (game p >>= g) Q' := fun log s => by
  rw [game_bind, game_bind]; exact Along.own (h s) fun l _ => Along.skip (h s) (u l s)
theorem ofResult_ok (b : β) : (ofResult (.ok b) : Host G β) = pure b := by
  have : returned (Result.ok b) = some b := by
    have h : ∃ x, Result.ok b = .ok x := ⟨b, rfl⟩
    rw [returned, dif_pos h]; exact congrArg _ (by simpa only [Result.ok.injEq] using h.choose_spec.symm)
  rw [ofResult, this]; rfl
theorem Both.call {p : Mo α} {c : Result β} {R : β → α → Prop} {f : α → Host G γ} {g : β → Host G δ} (h : Ref X c p R)
    (u : ∀ l a b, Runs X p.run l (some a) → R b a → Both X (f a) (g b) Q') : Both X (ofModel p >>= f) (ofResult c >>= g) Q' := fun log s => by
  obtain ⟨l, o, r⟩ := runs_total (X := X) p.run
  rw [ofModel_bind]
  refine Along.run r ?_
  cases o with
  | none => exact .free rfl
  | some a =>
    by_cases cl : Clean X l
    · obtain ⟨b, e, hb⟩ := spec_imp_exists (h l a r cl)
      rw [e, ofResult_ok, pure_bind]
      exact u l a b r hb _ s
    · simp only [Clean, not_forall, not_not] at cl
      obtain ⟨z, m, bad⟩ := cl
      exact .halts ⟨z, List.mem_append_left _ m, bad⟩
theorem both_call {p : Mo α} {c : Result β} {R : β → α → Prop} (h : Ref X c p R) : Both X (ofModel p : Host G α) (ofResult c) fun a b => R b a := by
  simpa using Both.call (G := G) (f := pure) (g := pure) h fun _ _ _ _ r => both_pure r
theorem model_pure (a : α) : (ofModel (pure a) : Host G α) = pure a := rfl
theorem both_drawn (n : ℕ) : Both X (game (ByteBlame.drawn (G := G) n)) (game (ByteBlame.drawn n)) fun a b => a = b ∧ a.length = n :=
  fun _ _ => .draw fun _ => .ret ⟨rfl, .inl ⟨_, _, rfl, rfl, rfl, List.length_ofFn⟩⟩

def Short' (w : List (ℕ × Bytes)) : Prop := ∀ y ∈ w, y.1 < 256 ∧ y.2.length < 2 ^ 60
theorem Short'.filter {w} (h : Short' w) (p) : Short' (w.filter p) := fun y m => h y (List.mem_of_mem_filter m)
variable {t : MoulinMajority.Task G} {i : Party G}
theorem both_words (ok : G.Ok) (v opens x) : Both X (words t i v opens x) (words t i v opens x) fun a b => a = b ∧ Short' a.1 := by
  unfold words
  refine both_same fun ⟨w, c⟩ => ?_
  dsimp only
  split_ifs with long
  · exact both_throw _
  · refine both_pure ⟨rfl, fun y m => ⟨?_, not_le.1 fun u => long ⟨y, m, u⟩⟩⟩
    obtain ⟨j, -, e⟩ := List.mem_filterMap.1 m
    obtain ⟨d, -, rfl⟩ := Option.map_eq_some_iff.1 e
    have := (ok.1 j).2; dsimp only; omega
variable {σ τ : Type} {S : σ → τ → Prop}
theorem both_feed {call : σ → ℕ → Bytes → Result (γ × σ)} {call' : τ → ℕ → Bytes → Mo (γ × τ)}
    (h : ∀ s h x d, S s h → x < 256 → d.length < 2 ^ 60 → Ref X (call s x d) (call' h x d) fun a b => a.1 = b.1 ∧ S a.2 b.2) :
    ∀ w, Short' w → ∀ s u, S s u → Both X (feed (G := G) ofModel call' w u) (feed ofResult call w s) fun a b => a.1 = b.1 ∧ S b.2 a.2
  | [], _, _, _, e => both_pure ⟨rfl, e⟩
  | (p, d) :: w, sh, s, u, e => by
    rw [feed, feed]
    refine Both.call (h s u p d e (sh (p, d) (by simp)).1 (sh (p, d) (by simp)).2) ?_
    rintro _ ⟨a, u'⟩ ⟨_, s'⟩ - ⟨rfl, e'⟩
    refine (both_feed h w (fun y m => sh y (by simp [m])) s' u' e').bind ?_
    rintro ⟨r, _⟩ ⟨_, _⟩ ⟨rfl, e''⟩
    exact both_pure ⟨rfl, e''⟩
variable {C : Calls Result σ α} {M : Calls Mo τ β} {O : α → β → Prop} (ok : G.Ok) (h : CallsRef X C M S O)
include ok h
theorem both_ended {s u} (e : S s u) (c) : Both X (ended ofModel t i M u c) (ended ofResult t i C s c) Eq := by
  have fin {s u} (e : S s u) : Both X ((·.1) <$> (ofModel (M.finding u true) : Host G _)) ((·.1) <$> ofResult (C.finding s true)) Eq :=
    (both_call (h.finding s u true e)).map fun _ _ r => r.1.symm
  unfold ended
  refine Both.call (h.asks s u e) ?_
  rintro _ b b' - r
  obtain rfl : b = b' := r.symm
  cases b
  · exact fin e
  · simp only [if_true]
    refine (both_words ok _ _ _).bind ?_
    rintro ⟨w, _⟩ _ ⟨rfl, sh⟩
    exact ((both_feed h.disclosure w sh s u e).map (Q' := fun a b => S b a) fun _ _ r => r.2).bind fun _ _ r => fin r
def Flew (O : α → β → Prop) (a : RoundsEnd G β) (b : RoundsEnd G α) : Prop :=
  a.2 = b.2 ∧ ((∃ y, a.1 = .inl y ∧ b.1 = .inl y) ∨ ∃ o o' v, a.1 = .inr (o, v) ∧ b.1 = .inr (o', v) ∧ O o' o)
theorem both_onward {next next'} (hn : ∀ s u v past, S s u → Both X (next u v past) (next' s v past) (Flew O)) (y) {s u} (e : S s u) (c past) :
    Both X (onward ofModel t i M next y u c past) (onward ofResult t i C next' y s c past) (Flew O) := by
  unfold onward
  split
  · refine Both.call (h.advance s u e) ?_
    rintro _ ⟨o, u'⟩ ⟨o', s'⟩ - ⟨r, k⟩
    dsimp only at r k ⊢
    cases r with
    | none => exact both_broke
    | some r => cases r with
      | none => dsimp only; split_ifs; exacts [hn _ _ _ _ (k nofun), both_broke]
      | some r =>
        dsimp only
        split_ifs
        exacts [both_pure ⟨rfl, .inr ⟨_, _, _, rfl, rfl, r⟩⟩, both_pure ⟨rfl, .inr ⟨_, _, _, rfl, rfl, r⟩⟩, both_broke]
  · exact (both_ended ok h e c).map fun _ _ r => r ▸ ⟨rfl, .inl ⟨_, rfl, rfl⟩⟩
theorem both_rounds : ∀ n {s u}, S s u → ∀ v x opens c past,
    Both X (rounds ofModel t i M n u v x opens c past) (rounds ofResult t i C n s v x opens c past) (Flew O)
  | 0, _, _, _, _, _, _, _, _ => both_broke
  | n + 1, s, u, e, v, x, opens, c, past => by
    rw [rounds, rounds]
    refine Both.call (h.owing s u e) ?_
    rintro _ ow _ - rfl
    refine (both_words ok _ _ _).bind ?_
    rintro ⟨w, at'⟩ _ ⟨rfl, sh⟩
    dsimp only
    split_ifs
    any_goals exact both_throw _
    all_goals
      refine (both_feed h.complaint _ (sh.filter _) s u e).bind ?_
      rintro ⟨_, u₁⟩ ⟨_, s₁⟩ ⟨-, e₁⟩
      refine (both_feed h.take _ (sh.filter _) s₁ u₁ e₁).bind ?_
      rintro ⟨y, u₂⟩ ⟨_, s₂⟩ ⟨rfl, e₂⟩
      refine both_onward ok h ?_ y e₂ _ _
      exact fun s u v past e => both_rounds n e _ _ _ _ _
end Refine.MoulinMajorityFull.Coordinator.Cd
