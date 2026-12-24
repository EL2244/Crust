import MoulinCores.Statement.Engine.EarlyRounds
import MoulinCores.Proof.Engine.Early.ToRuns

/-! # The counts of rounds are at least those of the views -/
noncomputable section
namespace MoulinCores.Run
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting Wire Frame Common.Prog Swap
namespace Soon
section Tools
variable {Q Q' α β : Type} {R : Q → Type} {R' : Q' → Type} {P P' : α → Prop} {x : Prog Q R α}
theorem Then {P' : β → Prop} {f : α → Prog Q R β} (h : Leaves P x) (h' : ∀ a, P a → Leaves P' (f a)) : Leaves P' (x >>= f) := by
  induction x with
  | ret a => exact h' a h
  | draw l k ih => exact fun b => ih b (h b)
  | ask z k ih => exact fun b => ih b (h b)
theorem Mapped {P : β → Prop} {f : α → β} (h : Leaves (fun a => P (f a)) x) : Leaves P (f <$> x) := by
  rw [map_eq_pure_bind]; exact Then h fun _ e => e
theorem Weaker (h : Leaves P x) (i : ∀ a, P a → P' a) : Leaves P' x := by rw [← bind_pure x]; exact Then h i
theorem All (x : Prog Q R α) (h : ∀ a, P a) : Leaves P x := by
  induction x with
  | ret a => exact h a
  | draw l k ih => exact ih
  | ask z k ih => exact ih
theorem Any (x : Prog Q R α) : Leaves (fun _ => True) x := All x fun _ => trivial
theorem Via (h : Leaves P x) (k : (z : Q) → Prog Q' R' (R z)) : Leaves P (x.via k) := by
  induction x with
  | ret a => exact h
  | draw l f ih => exact fun b => ih b (h b)
  | ask z f ih => exact Then (Any (k z)) fun b _ => ih b (h b)
end Tools
section Engine
variable {G : Setting} [G.Chosen] {X : G.Profile} {R : G.Real}
/-- The replies that a run has taken, plus one once it has sent. -/
def rounds : G.Run → ℕ | .live L => L.view.len + 1 | .joining L => L.view.len | _ => 0
/-- No run but `y` grows, and this one by one round at most. -/
def Grown (R R' : G.Real) (y : Option (G.H × ℕ)) : Prop :=
  R'.count = R.count ∧ ∀ j m, rounds (R'.runs j m) ≤ rounds (R.runs j m) + if y = some (j, m) then 1 else 0
omit [G.Chosen] in
theorem Grown.refl (y) : Grown R R y := ⟨rfl, fun _ _ => Nat.le_add_right ..⟩
omit [G.Chosen] in
theorem Grown.put {R' : G.Real} {i n u y} (c : R'.count = R.count) (e : R'.runs = put R.runs i n u)
    (h : rounds u ≤ rounds (R.runs i n) + if y = some (i, n) then 1 else 0) : Grown R R' y := ⟨c, fun j m => by
  rw [e, Setting.put]
  by_cases a : j = i
  · subst a
    by_cases b : m = n
    · subst b; simpa using h
    · simp [b]
  · simp [a]⟩
omit [G.Chosen] in
theorem send_view (L : G.Live) (t j y) : Leaves (fun o => o.1 ≠ .stop ∧ o.2.view = L.view) (L.send X t j y) := by
  unfold Live.send
  dsimp only
  split_ifs
  · exact Then (Any _) fun _ _ => ⟨nofun, rfl⟩
  · exact ⟨nofun, rfl⟩
  · exact ⟨nofun, rfl⟩
omit [G.Chosen] in
theorem advance_len (P : G.Program) (j v sent e) : Leaves (fun o => ∀ v', o = some v' → v'.len = v.len + 1) (advance call X P j v sent e) := by
  unfold advance
  dsimp only
  split
  · exact nofun
  · have last {c : Prop} [Decidable c] {x v'} (h : (if c then none else some (⟨v.rid, v.steps ++ [x]⟩ : G.View)) = some v') : v'.len = v.len + 1 := by
      split_ifs at h; cases h; simp [View.len]
    split_ifs
    · exact nofun
    all_goals
      exact Then (Any _) fun _ _ => Then (Any _) fun _ _ => Then (Any _) fun _ _ _ h => last h
end Engine

variable {p : Profile} {F : Frame p} {C : Finset p.Party} {C' : Sets p.Party p.f} {X : F.Rules C C'} {R : (F.setting C C').Real}
theorem sent_join {j n y r} (h : r ≠ .stop) : Mail.sent (F := F) (C := C) (C' := C') (.join j n y) r = some (j, n) := by cases r <;> first | rfl | exact (h rfl).elim
theorem sent_reply {j n y r} (h : r ≠ .stop) : Mail.sent (F := F) (C := C) (C' := C') (.reply j n y) r = some (j, n) := by cases r <;> first | rfl | exact (h rfl).elim
theorem mail_grown (z : F.Mail C C') : Leaves (fun r => Grown R r.2 (Mail.sent z r.1)) (engine X.profile z.call R) := by
  cases z with
  | hash z => exact Mapped (All _ fun _ => .refl _)
  | fix k => exact ⟨rfl, fun _ _ => Nat.le_add_right ..⟩
  | join j n y =>
    simp only [Mail.call, engine]
    split
    · rename_i L e
      split_ifs
      · exact Then (send_view ..) fun o h => .put rfl rfl (by rw [sent_join h.1, e, if_pos rfl, rounds, rounds, h.2])
      · exact .put rfl rfl (Nat.zero_le _)
    · exact .refl _
  | reply j n y =>
    simp only [Mail.call, engine]
    split
    · rename_i L e
      split_ifs
      · refine Then (advance_len ..) fun v h => ?_
        cases v with
        | none => exact .put rfl rfl (Nat.zero_le _)
        | some v => exact Then (send_view ..) fun o h' => .put rfl rfl (by rw [sent_reply h'.1, e, if_pos rfl, rounds, rounds, h'.2, h v rfl])
      · exact .put rfl rfl (Nat.zero_le _)
    · exact .refl _
  | verdict j n y =>
    simp only [Mail.call, engine]
    split
    · split_ifs <;> exact .put rfl rfl (Nat.zero_le _)
    · exact .refl _
/-- The invariant. -/
def Counted (s : F.Front) (k : Steps p) (R : (F.setting C C').Real) : Prop :=
  s.salts = R.count ∧ ∀ j m n, s.runs j m = some n → rounds (R.runs j m) ≤ k j n
theorem Counted.took {s : F.Front} {k} {R' : (F.setting C C').Real} {y} (h : Counted s k R) (g : Grown R R' y) :
    Counted s (y.elim k fun y => s.took k y.1 y.2) R' := by
  refine ⟨h.1.trans g.1.symm, fun j m n e => (g.2 j m).trans ?_⟩
  have := h.2 j m n e
  obtain _ | ⟨i, u⟩ := y
  · simpa using this
  · have up : k j n ≤ s.took k i u j n := by
      unfold Front.took
      cases s.runs i u with
      | none => exact le_rfl
      | some n' =>
        by_cases a : j = i
        · subst a
          by_cases b : n = n'
          · subst b; simp
          · simp [b]
        · simp [a]
    split_ifs with c
    · cases c; simp [Front.took, e, this]
    · exact this.trans up
theorem start_leaves (j x w) : Leaves (fun r => r.2.count = R.count ∧ (r.1 = none → r.2.runs = R.runs) ∧
    ∀ i m, rounds (r.2.runs i m) ≤ rounds (R.runs i m) ∧ (r.1 ≠ none → rounds (r.2.runs j (R.count j)) = 0)) (engine X.profile (.start j x w) R) := by
  simp only [engine]
  split
  · exact ⟨rfl, fun _ => rfl, fun _ _ => ⟨le_rfl, fun h => (h rfl).elim⟩⟩
  · split_ifs
    · refine fun rid => ⟨rfl, nofun, fun i m => ⟨?_, fun _ => by simp [Setting.put, rounds, View.len]⟩⟩
      simpa using (Grown.put (R := R) (R' := { R with runs := Setting.put R.runs j (R.count j) _ }) (y := none) rfl rfl (Nat.zero_le _)).2 i m
    · exact ⟨rfl, fun _ => rfl, fun _ _ => ⟨le_rfl, fun h => (h rfl).elim⟩⟩
theorem engined_eq : engined X = lift (lift (engine X.profile)) := by
  funext c R; rcases c with (c | z) | z
  · simp only [engined, lift, port, via_via, via_call]
  · simp only [engined, lift, via_map, via_call, Frame.hashed]
  · rfl
theorem early_counted (ν N always key c) (s : F.Home C C') (k) (h : Counted s.toFront k R) : Leaves (fun r => Counted r.1.2.1.toFront r.1.2.2 r.2)
    ((early ν N (F.mailPorts C C') always Mail.sent key c (s, k)).serve (lift (lift (engine X.profile))) R) := by
  have at' {γ : Type} {P : γ × (F.setting C C').Real → Prop} (c : (F.setting C C').Call) (R) (f : Call.Ans _ c → γ)
      (h : Leaves (fun r => P (f r.1, r.2)) (engine X.profile c R)) : Leaves P ((f <$> port (F := F) (call c)).serve (lift (lift (engine X.profile))) R) := by
    rw [serve_map, serve_port, serve_call]; exact Mapped (Via h _)
  have still {R'} (a : R'.count = R.count) (b : R'.runs = R.runs) : Counted s.toFront k R' := ⟨h.1.trans a.symm, b ▸ h.2⟩
  have start (j x w) : Leaves (fun r => Counted s.toFront k r.2) (engine X.profile (.start j x w) R) :=
    Weaker (start_leaves j x w) fun r e => ⟨h.1.trans e.1.symm, fun i m n u => (e.2.2 i m).1.trans (h.2 i m n u)⟩
  rcases c with ((z | z | ⟨a, b⟩ | j | ⟨j, o | x⟩ | ⟨j, n⟩ | ⟨j, n⟩ | ⟨x, m⟩ | z) | y) | a | ⟨a, v⟩
  · simp only [early, serve_map, serve_hashed]; exact Mapped (Mapped (All _ fun _ => h))
  · simp only [early, turnWith, turn, serve_map]
    split_ifs
    · rw [serve_map, serve_look]; exact Mapped (Mapped (Mapped (All _ fun _ => h)))
    · exact h
  · have stores (g : F.Position × Entry → _ × _) (l : List _) : ∀ R' : (F.setting C C').Real, R'.count = R.count ∧ R'.runs = R.runs →
        Leaves (fun r => r.2.count = R.count ∧ r.2.runs = R.runs)
          ((l.forM fun i => port (F := F) ((F.mailPorts C C').store i (g i).1 (g i).2)).serve (lift (lift (engine X.profile))) R') := by
      induction l with
      | nil => exact fun _ e => e
      | cons i l ih =>
        intro R' e
        simp only [List.forM_eq_forM, List.forM_cons, serve_seq, serve_port, mailPorts, serve_call] at ih ⊢
        exact ih _ e
    simp only [early, turnWith, turn, serve_map]
    split
    · exact h
    · rw [serve_ite]
      refine Mapped ?_
      generalize Option.isSome _ = z
      cases z
      · exact h
      · rw [if_pos rfl, serve_seq]
        exact Then (stores (fun i => (_, _)) _ R ⟨rfl, rfl⟩) fun r e => still e.1 e.2
  · simp only [early, turnWith, turn, serve_map]
    split_ifs
    · exact h
    · refine Mapped (at' (.draw j) R _ ?_)
      simp only [engine]
      split_ifs
      · exact fun g => ⟨by simp [h.1], h.2⟩
      · exact h
  · simp only [early, turnWith, serve_map]
    split_ifs
    · split
      · exact h
      · rename_i s' e
        simp only [serve_seq, serve_sample, bind_map_left, serve_port, mailPorts, serve_call]
        refine Mapped (Then (Any _) fun y _ => Then (Via (start_leaves j _ _) _) fun r u => ?_)
        obtain ⟨_ | b, R'⟩ := r
        · exact still u.1 (u.2.1 rfl)
        · unfold Front.join at e
          dsimp only at e
          split_ifs at e
          cases e
          refine ⟨?_, fun i m n z => ?_⟩
          · show (s.list o).salts = _
            unfold Front.list; split_ifs <;> exact h.1.trans u.1.symm
          · by_cases c : i = j ∧ m = R.count j
            · rw [c.1, c.2, (u.2.2 i m).2 nofun]; exact Nat.zero_le _
            · refine (u.2.2 i m).1.trans (h.2 i m n ?_)
              rw [← z]
              show _ = update s.runs j (update (s.runs j) (s.salts j) _) i m
              by_cases a : i = j
              · subst a; rw [update_self, update_of_ne fun b => c ⟨rfl, b.trans (congrFun h.1 i)⟩]
              · rw [update_of_ne a]
    · exact Mapped (at' (.start j _ _) R _ (start ..))
  · simp only [early, turnWith, turn]; rw [serve_map]; exact Mapped (at' (.start j _ _) R _ (start ..))
  · simp only [early, turnWith, turn, serve_map]
    split
    · split_ifs
      · simp only [serve_seq, serve_port, mailPorts, serve_call, engine]
        cases (R.runs j n).result <;> exact h
      · exact h
    · exact h
  · simp only [early, turnWith, turn]
    cases s.runs j n <;> exact h
  · simp only [early, turnWith, turn, serve_map]
    split_ifs
    · rw [serve_seq, serve_quiet (g' := fun | .inl z => hashed z | .inr z => pure z.refuse) (by rintro (z | z) s; exacts [serve_hashed .., rfl]), bind_map_left]
      refine Mapped (Then (Any _) fun r _ => ?_)
      dsimp only
      split
      · rw [serve_seq, serve_quiet (g' := fun | .inl z => hashed z | .inr z => look z) (by rintro (z | z) s; exacts [serve_hashed .., serve_look ..]), bind_map_left]
        exact Then (Any _) fun _ _ => h
      · exact h
    · exact h
  · exact at' z.call R _ (Weaker (mail_grown z) fun r g => h.took g)
  · exact at' (.result y.1 y.2) R _ h
  · exact h
  · simp only [early]
    split_ifs
    · rw [serve_map, serve_look]; exact Mapped (Mapped (All _ fun _ => h))
    · exact h
end Soon
open Soon

theorem readyInTime : ReadyInTime := by
  intro p F C C' X ν N always key α P hid
  rw [engined_eq, serve_serve_pair]
  have all (u : (F.Home C C' × Steps p) × (F.setting C C').Real) (h : Counted u.1.1.toFront u.1.2 u.2) : Leaves (fun r => Counted r.2.1.1.toFront r.2.1.2 r.2.2)
      (P.serve (fun x u => (fun r => (r.1.1, r.1.2, r.2)) <$> (early ν N (F.mailPorts C C') always Mail.sent key x u.1).serve (lift (lift (engine X.profile))) u.2) u) := by
    induction P using Prog.induction_do generalizing u with
    | hp a => exact h
    | hs β l f ih => simp only [serve_seq, serve_sample, bind_map_left]; exact fun b => ih b u h
    | hc x f ih => simp only [serve_seq, serve_call]; exact Then (Mapped (early_counted ν N always key x _ _ h)) fun r hr => ih _ _ hr
  exact Mapped (Weaker (all _ ⟨rfl, nofun⟩) fun r h a o ho pr sz l hl m L e e' le =>
    ⟨o, ho, pr, sz, l, hl, (Nat.succ_le_succ le).trans ((congrArg rounds e').ge.trans (h.2 l m _ e))⟩)

end MoulinCores.Run
