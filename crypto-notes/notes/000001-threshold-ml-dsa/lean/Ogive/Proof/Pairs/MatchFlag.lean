import Ogive.Proof.Pairs.MatchFlagCall
/-! # Flags at a party of B, on both sides -/
noncomputable section
namespace Ogive.Pairs.Sym.Fit
open Classical Common Common.Hop
open Function hiding eval
open Ogive.Pairs.Front (InB Hid)
variable {slots : Bool} {Γ : Setting} {α β : Type}
section
variable (pid : Hash) (S : Seats slots Γ) (p : Fin 4) (x : Key)
theorem only_enter (d₁ c coin) : Only NoCommit (enter pid S p x d₁ c coin).run := by
  unfold enter; split
  · exact .step (.lift (wide_noCommit.coinOf trivial _)) fun _ => .step trivial fun _ => .lift <| .bind (wide_noCommit.H trivial) fun _ =>
      .bind (wide_noCommit.stream trivial _) fun _ => .bind (only_taken trivial) fun _ => .bind (wide_noCommit.H trivial) fun _ =>
      .bind (wide_noCommit.begin trivial _) fun _ => trivial
  · trivial
  · trivial
theorem only_bodies (w) {how} (hh : ∀ y, Only NoCommit (how y)) (l m used out c) : Only NoCommit (bodies pid S p x w how l m used out c) := by
  induction l generalizing m used out c with
  | nil => trivial
  | cons y l ih =>
    refine .bind (hh y) ?_
    rintro ⟨flag, z⟩
    refine .bind (wide_noCommit.H trivial) fun _ => .bind (only_taken trivial) fun _ => .bind (wide_noCommit.H trivial) fun _ =>
      .bind (wide_noCommit.keys trivial _ _ _) fun _ => .bind (wide_noCommit.H trivial) fun _ => .bind (wide_noCommit.H trivial) fun _ => ?_
    cases flag
    · exact .bind (.pure _) fun _ => .bind (wide_noCommit.H trivial) fun _ => ih _ _ _ _
    · exact .bind (wide_noCommit.keys trivial _ _ _) fun _ => .bind (wide_noCommit.H trivial) fun _ => ih _ _ _ _
end
variable {A : Mat} {s : Pair} {c : Cells slots Γ} {i : Γ.Party} {t t' : Shade slots Γ} {ℓ : Trace slots Γ} {T : Written slots Γ} {κ : Named.Deep slots Γ}
  {k : Keeper slots Γ}
theorem Le.lifted {x : Code slots Γ (α × Keeper slots Γ)} {y : Named.Code slots Γ (α × Named.Keeper slots Γ)} {l κ₀}
    (h : Le A s c (x t) l (y t') κ (Ends A s c i κ₀)) : Le A s c ((OptionT.lift x).run t) l ((OptionT.lift y).run t') κ (EndsOpt A s c i κ₀) :=
  Le.bind (p := x t) (q := y t') (h.mono fun _ _ _ _ _ e => Le.pure fun _ => ⟨congrArg some e.1, fun _ m => Option.some.inj m ▸ e.2.1, e.2.2⟩)
/-- The live places, and uniform strings for the dead ones. -/
theorem tail_le (h : Low s c t ℓ T t' κ) (tidy : Tidy i k) (b : InB i) {d₁ l P} (e : k.lists d₁ = some l) (e' : k.pools l.pid = some P)
    (group : groupOf P.p = hidden Γ) (rest x) (live : List Bool) (lives : List Place) (own : ∀ y ∈ lives, l.places[y.1]? = some y.2.1) (fill ch node) (first : α)
    (j : Word × (Fin 64 → Key) → Bodies → Bodies) (n : ℕ) :
    Le A s c ((alive A rest l.pid P.S P.p x l.more.w live lives 0 ⟨0, fill, ch, node, l.more.sym, l.more.gone⟩ >>= fun r => do
        let u ← (sample (unif (Word × (Fin 64 → Key))) : Below slots Γ _)
        pure ((first, j u r.out), k.setList d₁ (some ⟨l.pid, l.mu, l.places, ⟨l.more.w, some { r.c with done := n }, l.pid, P.S, r.node, r.sym, r.gone⟩⟩))) t) (ℓ, T)
      ((Named.run (bodies l.pid P.S P.p x l.more.w (fun y => pure (live.getD y.1 false, if y.1 < 64 then
          l.places[y.1]?.elim 0 fun x => if live[y.1]? = some true then relOf κ.1 t'.number x else 0 else 0)) lives 0 0 fill
          (readChain (held A s c) l.pid P.S node l.more.sym l.more.gone ch)) >>= fun r => do
        let u ← Named.draw (unif (Word × (Fin 64 → Key)))
        pure ((first, j u r.1), (k.map (After.read (held A s c))).setList d₁ (some ⟨l.pid, l.mu, l.places, ⟨l.more.w, some { r.2 with done := n }⟩⟩))) t') κ
      (Ends A s c i κ.1) := by
  have agree := Tabs.agrees A (s := s) h.tabs
  obtain ⟨seen, -, -, sym, gone, -⟩ := tidy.2 d₁ l e
  refine h.onLeft ((reach_noCommit P.S).alive agree.pub ..) (.alive _ _ _ _ _ _ _ _ _ _ _) fun t₁ snd h₁ => ?_
  have ok q (m : .check q ∈ asked (said A s c T) (alive A rest l.pid P.S P.p x l.more.w live lives 0 ⟨0, fill, ch, node, l.more.sym, l.more.gone⟩ t)) : q :=
    snd.check (List.mem_append_left _ m)
  obtain ⟨q, -, g⟩ := agree.alive rest l.pid P.S x l.more.w t group live (fun y => pure (live.getD y.1 false, if y.1 < 64 then
      l.places[y.1]?.elim 0 fun x => if live[y.1]? = some true then relOf κ.1 t'.number x else 0 else 0)) (fun _ _ _ => h.tabs.fits A s c id) lives 0
      ⟨0, fill, ch, node, l.more.sym, l.more.gone⟩ (fun y m => ⟨rfl, fun f => by
    obtain ⟨a, u⟩ := alive_marks _ A rest l.pid P.S P.p x l.more.w live lives 0 _ t ok m
    have v : live[y.1]? = some true := by
      rw [List.getD_eq_getElem?_getD] at f
      rcases w : live[y.1]? with _ | _ | _ <;> simp only [w, Option.getD_none, Option.getD_some, Bool.false_eq_true] at f ⊢
    simp only [eval_pure, if_pos a, own y m, Option.elim_some, if_pos v]
    exact h₁.released snd (List.mem_append_left _ (u f).1) (List.mem_append_left _ (u f).2)⟩) ok
  have y := alive_sym (said A s c T) A rest l.pid P.S P.p x l.more.w live lives 0 ⟨0, fill, ch, node, l.more.sym, l.more.gone⟩ t sym
  refine h₁.onRight (noDraw_bodies _ _ _ _ _ (fun _ => noDraw_pure _) _ _ _ _ _) (only_bodies _ _ _ _ _ (fun _ => .pure _) _ _ _ _ _) fun t₂ u h₂ => ?_
  rw [show eval (shown c T) _ = _ from q]
  refine Le.draw _ fun z => Le.pure fun _ => ⟨?_, tidy.setList d₁ ?_, rfl, h₂⟩
  · simp only [onKeeper, Keeper.map_setList, Option.map_some, Listed.map, After.read_eq, Run.read, readChain]
  rintro _ ⟨⟩
  exact ⟨seen, rfl, fun P' m => by rw [e'] at m; cases m; rfl, y, fun n => (congrFun g n).trans (gone n), fun m => (m b).elim⟩
theorem flags_le (h : Low s c t ℓ T t' κ) (tidy : Tidy i k) (b : InB i) (tv rest live d₁ start n coin) :
    Le A s c (flagsB true A tv rest i k live d₁ start n coin t) (ℓ, T)
      (Named.flags A tv live (k.map (After.read (held A s c))) d₁ start n coin t') κ (Ends A s c i κ.1) := by
  have agree := Tabs.agrees A (s := s) h.tabs
  have fit {x : Hd slots Γ} (m : ¬ x.late := by exact id) := h.tabs.fits A s c m
  refine Le.shut tidy d₁ ?_
  simp only [run_need, Keeper.map_lists, Keeper.map_pools]
  rcases e : k.lists d₁ with _ | l
  · exact h.refused
  obtain ⟨seen, pid, seat, sym, gone, -⟩ := tidy.2 d₁ l e
  simp only [Option.map_some, Option.elim_some]
  rcases e' : k.pools l.pid with _ | P
  · exact h.refused
  have reach := reach_noCommit P.S
  simp only [Option.elim_some, run_lift]
  refine h.onLeft (Reach.seated ..) (.seated _ _ _ _) fun t₁ n₁ h => ?_
  have group : groupOf P.p = hidden Γ := (n₁.check (p := P.S P.p = i ∧ (InB i ↔ groupOf P.p = hidden Γ)) (by simp [seated])).2.1 b
  generalize asked (said A s c T) (seated i l.pid P.S P.p t) ++ ℓ = ℓ₁ at h ⊢
  clear n₁
  rcases live with _ | live
  · rcases coin with _ | coin
    · exact h.refused
    · exact h.refuse _ fun _ => rfl
  simp only [Option.elim_some, pure_bind]
  have done : (l.more.read (held A s c)).chain.elim 0 (·.done) = l.more.chain.elim 0 (·.done) := by
    rw [After.read_eq]; cases l.more.chain <;> rfl
  rw [done]
  by_cases r : start = l.more.chain.elim 0 (·.done) ∧ 1 ≤ n ∧ start + n ≤ l.places.length ∧ (slots → n = l.places.length)
  swap
  · rw [test_neg r, test_neg r]; exact h.refused
  rw [test_pos r, test_pos r, run_step, run_step]
  refine h.onLeft (reach.enterB agree.pub ..) (.enterB _ _ _ _ _ _ _ _) fun t₂ _ h => ?_
  refine h.onRight (noDraw_enter _ _ _ _ _ _ _) (only_enter _ _ _ _ _ _ _) fun t₂' u₂ h => ?_
  have q := agree.enterB l.pid P.S (P.more.string.getD 0) t₁ group d₁ l.more.node l.more.sym l.more.gone l.more.chain coin (fun _ => fit) fun _ => gone
  rw [After.read_eq, pid, ← seat P e', ← q]
  generalize asked (said A s c T) _ ++ ℓ₁ = ℓ₂ at h ⊢
  rcases (eval (said A s c T) ((enterB l.pid P.S P.p (P.more.string.getD 0) d₁ l.more.node l.more.chain coin).run t₁)).1 with _ | ⟨first, ch, node⟩
  · exact h.refused
  simp only [Option.elim_some, Option.map_some]
  refine Le.lifted ?_
  have picksOnly (Y : Type) (l : Listed Y) := wide_noCommit.picks (slots := slots) (Γ := Γ) (fun _ _ _ => trivial) A tv d₁ l ch.coin start n
  refine h.onLeft (.run agree.pub (noDraw_picks _ _ _ _ _ _ _) (picksOnly _ _)) (.run _) fun t₃ _ h => ?_
  refine h.onLeft (.forM fun _ => .mark _) (.forM fun _ => .mark _) fun t₄ _ h => ?_
  refine h.onLeft (reach.coinOf agree.pub _ (succ_ne _) _) (.run _) fun t₅ _ h => ?_
  refine h.onLeft (Reach.pieceOf ..) (.pieceOf _ _ _) fun t₆ _ h => ?_
  refine h.onRight (noDraw_picks _ _ _ _ _ _ _) (picksOnly _ _) fun t₃' u₃ h => ?_
  refine h.onRight (noDraw_each fun _ => Sym.noDraw_coinOf _ _ _ _) (.each fun _ => wide_noCommit.coinOf trivial _) fun t₄' u₄ h => ?_
  refine Le.still (b := fun m => l.places[m.val]?.elim 0 fun x => if live[m.val]? = some true then relOf κ.1 t₄'.number x else 0)
    (.each fun _ => .elim (.pure _) fun _ => .ite (firm_released _) (.pure _)) (evR_each fun m => ?_) ?_
  · cases l.places[m.val]? with
    | none => rfl
    | some x => simp only [Option.elim_some]; split_ifs <;> rfl
  generalize asked (said A s c T) (pieceOf l.pid P.S d₁ t₅) ++ _ = ℓ₆ at h ⊢
  have cn : (readChain (held A s c) l.pid P.S node l.more.sym l.more.gone ch).coin = ch.coin := rfl
  simp only [agree.run, agree.pieceOf, agree.keeps.coin, picks_map, cn, if_true]
  have own y (m : y ∈ eval (shown c T) (picks A tv d₁ l ch.coin start n)) := mem_picks m
  generalize eval (shown c T) (picks A tv d₁ l ch.coin start n) = places at own ⊢
  generalize eval (shown c T) (each 2 (coinOf l.pid P.S d₁)) = real
  replace own y (m : y ∈ places.filter fun y => ch.coin = real ∧ y.1 < live.length) := own y (List.mem_filter.1 m).1
  generalize places.filter _ = lives at own ⊢
  have tail fill ℓ' (h : Low s c t₆ ℓ' T t₄' (κ.1, u₄)) := tail_le (A := A) h tidy b e e' group rest (P.more.string.getD 0) live lives own fill ch node first
    (fun u out => (fun m => if lives.length ≤ m ∧ m < places.length then u.1 m else out.1 m,
      fun m => if lives.length ≤ m ∧ m < places.length then u.2 m else out.2.1 m, out.2.2)) (start + n)
  unfold fillOf; split_ifs
  · exact tail _ _ h
  · exact Le.once (x := .str l.pid P.S (.fill ch.d (P.S P.p) (P.more.string.getD 0))) fun y => tail _ _ (h.cons trivial)
theorem holdsFlags : HoldsFlags := by
  rintro slots Γ a s c (_ | m) ⟨σ, t⟩ ⟨ℓ, T⟩ ⟨φ, t'⟩ κ b ⟨top, low⟩
  · exact b.elim
  cases m with
  | flags i d₁ start n coin =>
    simp only [reply, Named.reply, answer, Named.answer]
    rcases e : σ.key with _ | rest
    · rw [top.key, e]; exact Le.pure fun _ => ⟨rfl, .inr ⟨top, low⟩⟩
    · rw [top.key, e, (top.keyed rest e).2.1, top.live]
      simp only [Option.map_some, Option.elim_some, if_pos (show InB i from b)]
      exact at_le (σ := σ) (φ := φ) (i := i) top e (flags_le low (top.tidy i) b _ rest _ d₁ start n coin)
  | _ => exact b.elim
end Ogive.Pairs.Sym.Fit
