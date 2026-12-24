import LargeTables.Proof.Join.Runs.Ports
import MoulinCores.Proof.Engine.Runs.ToRuns
import Common.Ladder.Pruned

/-! # The game as an environment of the engine: its counts -/
noncomputable section
namespace LargeTables.Run.Bridging
open Common Common.KeyOnly Common.Prog Finset Function Classical LargeTables.Setting Frame
open MoulinCores.Run.Swap (calls_aside calls_forM)
open MoulinTables (Shares)
open SeedEngine.Setting (Few)

section General
variable {Q Q' α β γ σ : Type} {R : Q → Type} {R' : Q' → Type} {f : (c : Q) → R c → Option β}
/-- On each path the result and the values that are read from calls meet T. -/
def Adds (f : (c : Q) → R c → Option β) : Prog Q R α → Finset β → (α → Finset β → Prop) → Prop
  | .ret a, S, T => T a S
  | .draw _ k, S, T => ∀ b, Adds f (k b) S T
  | .ask c k, S, T => ∀ r, Adds f (k r) (S ∪ (f c r).toFinset) T
theorem Adds.few {x : Prog Q R α} {S m} (h : Adds f x S fun _ S => #S ≤ m) : Few f m x S := by
  induction x generalizing S with
  | ret a => exact h
  | draw l k ih => exact fun b => ih b (h b)
  | ask c k ih => exact fun r => ih r (h r)
theorem Adds.bind {x : Prog Q R α} {k : α → Prog Q R γ} {S T T'} (h : Adds f x S T) (hk : ∀ a S', T a S' → Adds f (k a) S' T') : Adds f (x >>= k) S T' := by
  induction x generalizing S with
  | ret a => exact hk a S h
  | draw l g ih => exact fun b => ih b (h b)
  | ask c g ih => exact fun r => ih r (h r)
theorem Adds.map {x : Prog Q R α} {k : α → γ} {S T} {T' : γ → Finset β → Prop} (h : Adds f x S T) (hk : ∀ a S', T a S' → T' (k a) S') : Adds f (k <$> x) S T' := by
  rw [map_eq_pure_bind]; exact h.bind hk
theorem Adds.quiet {o : Q → Bool} (ho : ∀ c r, o c = false → f c r = none) {x : Prog Q R α} (h : x.Calls o 0) (S) : Adds f x S fun _ S' => S' = S := by
  induction x with
  | ret a => rfl
  | draw l g ih => exact fun b => ih b (h b)
  | ask c g ih =>
    intro r
    rw [ho c r (by simpa using h.1), Option.toFinset_none, union_empty]
    exact ih r ((h.2 r).mono (Nat.sub_le ..))
theorem Adds.serve {f' : (c : Q') → R' c → Option β} {k : (c : Q) → σ → Prog Q' R' (R c × σ)}
    (hk : ∀ c s S, Adds f' (k c s) S fun r S' => S' = S ∪ (f c r.1).toFinset) {x : Prog Q R α} {S T} (h : Adds f x S T) (s : σ) :
    Adds f' (x.serve k s) S fun r => T r.1 := by
  induction x generalizing S s with
  | ret a => exact h
  | draw l g ih => exact fun b => ih b (h b) s
  | ask c g ih => exact (hk c s S).bind fun r S' e => ih r.1 (e ▸ h r.1) r.2
/-- The values, read on the first family of calls. -/
def up {Y : Type} {U : Y → Type} (f : (c : Q) → R c → Option β) : (c : Q ⊕ Y) → Two R U c → Option β | .inl c, r => f c r | .inr _, _ => none
theorem Adds.aside {Y : Type} {U : Y → Type} (μ : (y : Y) → PMF (U y)) {x : Prog (Q ⊕ Y) (Two R U) α} {S T} (h : Adds (up f) x S T) : Adds f (aside μ x) S T := by
  refine (h.serve (f' := f) ?_ _).map fun _ _ h => h
  rintro (c | c) t S
  · exact fun r => rfl
  · simp only [keeps]; split
    exacts [(union_empty _).symm, fun _ => (union_empty _).symm]
theorem Adds.host {β' : Type} {f' : (c : Q') → R' c → Option β'} (g : β → β') {k : (c : Q) → σ → Prog Q' R' (R c × σ)}
    (hk : ∀ c s S, Adds f' (k c s) S fun r S' => ∀ y ∈ S', y ∈ S ∨ ∃ x, f c r.1 = some x ∧ g x = y) {x : Prog Q R α} {S₀ m} (h : Few f m x S₀) {S} (e : S ⊆ S₀.image g) (s : σ) :
    Adds f' (x.serve k s) S fun _ S => #S ≤ m := by
  induction x generalizing S S₀ s with
  | ret a => exact ((card_le_card e).trans card_image_le).trans h
  | draw l k ih => exact fun b => ih b (h b) e s
  | ask c k ih => exact (hk c s S).bind fun r S' i => ih r.1 (h r.1) (fun y hy => by
      rw [image_union, mem_union]
      exact (i y hy).imp (e ·) fun ⟨x, a, b⟩ => mem_image.2 ⟨x, by simp [a], b⟩) r.2
theorem few_prune {x : Prog Q R α} {S m} (h : Few f m x S) : Few f m (prune x) S := by
  induction x generalizing S with
  | ret a => exact h
  | draw l k ih => exact fun b => ih _ (h _)
  | ask c k ih => exact fun r => ih r (h r)
end General

variable {p : Profile} {F : Frame p} (C C' : Finset p.Party) (N : ℕ) (ν : Shares → PMF Pair) (dealer : Bool)
variable {Q Z β : Type} {A : Q → Type} {B : Z → Type} {o : Q → Bool}
/-- The mark, on the calls of code. -/
abbrev marked (o : Q → Bool) : ((Q ⊕ Bytes) ⊕ F.Table) ⊕ Wire.Table F.rings → Bool := Sum.elim (Sum.elim (Sum.elim o fun _ => false) fun _ => false) fun _ => false
theorem calls_port {α : Type} {x : Prog Q A α} {n} (h : x.Calls o n) : (port (F := F) x).Calls (marked o) n := by
  simpa [port] using Calls.via (k := 1) (o' := marked (F := F) o) (fun z => by simpa using Calls.call (o := marked (F := F) o) (.inl (.inl (.inl z)))) h
theorem calls_macs {γ : Type} {g : p.Party → F.Code Q A γ} (h : ∀ i, (g i).Calls (marked o) 0) : (each p.N g).Calls (marked o) 0 := Calls.each (a := 0) h
theorem calls_list (h : F.Home) (j l o₁ o₂ y) : (h.list C j l o₁ o₂ y : F.Code Q A _).Calls (marked o) 0 :=
  Calls.bind_le (a := 0) (b := 0) (calls_macs fun _ => Calls.ite (Calls.call_zero rfl 0) trivial) (fun _ => trivial) le_rfl
theorem calls_hosting (E : Ports F Q A Z β B) {c : Bytes ⊕ F.Turn Z → Bool} (store : ∀ e y, (E.store e y).Calls o 0) (result : ∀ j n, (E.result j n).Calls o 0)
    (draw : ∀ j, (E.draw j).Calls o (c (.inr (.draw j))).toNat) (start : ∀ j x a, (E.start j x a).Calls o (c (.inr (.start j x))).toNat)
    (pass : ∀ z, (E.pass z).Calls o (c (.inr (.engine z))).toNat) (key : KeyOnly.Key) (x s) :
    (hosting C C' N E dealer ν key x s).Calls (marked o) (1 * (c x).toNat) := by
  have move (x : Wire.Move F.rings) : (s.desk.move C N hashed ν x : F.Code Q A _).Calls (marked o) 0 := by
    rw [move_eq]
    exact Calls.via (k := 0) (o := fun _ => false) (m := 0) (by rintro (z | z) <;> exact Calls.call_zero rfl _) (Calls.none _ 0)
  rcases x with z | _ | ⟨y, r⟩ | j | ⟨j, x⟩ | ⟨j, n⟩ | ⟨j, a, y⟩ | g | _ | x | z
  case inr.move =>
    refine Calls.mono (a := 0) ?_ (Nat.zero_le _)
    rcases x with _ | _ | _ | _ | x
    iterate 4 exact (move _).map
    cases x <;> first | exact (move _).map | exact (Calls.sample _ _).map
  all_goals simp only [hosting, turn, one_mul]
  · exact (Calls.call_zero rfl _).map
  · trivial
  · generalize (if dealer then some key else none : Option KeyOnly.Key) = dl
    generalize Finset.toList _ = l
    split
    · exact Calls.ite (Calls.bind_le (b := 0) (calls_forM (k := 0) (fun i => calls_port (store ..)) l) (fun _ => Calls.pure _ 0) (by simp)) trivial
    · trivial
  · exact (calls_port (draw j)).map
  · split
    · exact Calls.ite trivial (Calls.ite (Calls.sample_bind fun a => Calls.bind_le (b := 0) (calls_port (start ..)) (fun _ => trivial) le_rfl)
        (by rw [pure_bind]; exact Calls.bind_le (b := 0) (calls_port (start j x 0)) (fun _ => trivial) le_rfl))
    · trivial
  · cases s.runs j n with
    | none => trivial
    | some r =>
      refine Calls.bind_le (a := 0) (b := 0) (calls_port (result ..)) (fun r => ?_) (Nat.zero_le _)
      split
      exacts [calls_list .., Calls.bind_le (a := 0) (b := 0) (Calls.call_zero rfl 0) (fun _ => calls_list ..) le_rfl, trivial, trivial]
  · split
    · refine Calls.bind_le (a := 0) (b := 0) (calls_macs fun _ => Calls.ite (Calls.call_zero rfl 0) trivial) (fun _ => ?_) (Nat.zero_le _)
      split_ifs <;> first | trivial | exact calls_list ..
    · trivial
  · exact (Calls.call_zero rfl _).map
  · trivial
  · exact (calls_port (pass z)).map
theorem calls_ending (m) (h : F.Home) : (ending (A := A) m h).Calls (Sum.elim o fun _ => false) 0 := by
  unfold ending; split
  exacts [Calls.bind_le (Calls.accepts (k := 0) (fun z => Calls.call_zero rfl 0) ..) (fun _ => Calls.pure _ 0) le_rfl, trivial]
theorem calls_play (E : Ports F Q A Z β B) {c : Bytes ⊕ F.Turn Z → Bool} (store : ∀ e y, (E.store e y).Calls o 0) (result : ∀ j n, (E.result j n).Calls o 0)
    (draw : ∀ j, (E.draw j).Calls o (c (.inr (.draw j))).toNat) (start : ∀ j x a, (E.start j x a).Calls o (c (.inr (.start j x))).toNat)
    (pass : ∀ z, (E.pass z).Calls o (c (.inr (.engine z))).toNat) {P : F.Player Z β B (Bytes × Sig)} {n} (h : Prog.Calls c P n) :
    (closed (play C C' N E dealer ν P)).Calls o n := by
  rw [play_eq]
  exact calls_aside _ (Calls.sample_bind fun key => Calls.bind_le (a := 1 * n) (b := 0)
    (calls_aside _ (calls_aside _ (Calls.serve (calls_hosting C C' N ν dealer E store result draw start pass key) h _))) (fun r => calls_ending ..) (by omega))

/-- The call is a start. -/
def isStart {G : Setting} : G.Call → Bool | .start .. => true | _ => false
theorem few_play {P : F.Forger} {m} 
    {f : (c : Bytes ⊕ F.Turn F.Mail) → Two (fun _ => Out) (Turn.Reply F.setting.Sent fun z : F.Mail => Call.Ans _ z.call) c → Option (F.Order × (p.Party → F.Dg))}
    (hf : ∀ j x r, f (.inr (.start j x)) (some r) = some x) (h : Few f m P ∅) : Few Call.taken m (closed (play C C' N F.mailPorts dealer ν P)) ∅ := by
  have q : ∀ (c : F.setting.Call) r, isStart c = false → Call.taken c r = none := by rintro (_ | _ | _ | _ | _ | _ | _) r e <;> first | rfl | cases e
  rw [play_eq]
  refine Adds.few (Adds.aside _ (Adds.bind (x := sample _) (T := fun _ S => S = ∅) (fun _ => rfl) fun key S₀ e₀ => ?_))
  subst e₀
  refine (Adds.bind (T := fun _ S => #S ≤ m) (Adds.aside _ (Adds.aside _ (Adds.host (f := f) Sum.inl ?_ h (empty_subset _) _))) fun r S hS => ?_)
  · intro c s S
    by_cases e : ∃ j x, c = .inr (.start j x)
    · obtain ⟨j, x, rfl⟩ := e
      have one (a : F.setting.Priv) (k : Option (F.Dg × F.setting.Sent) → F.Home) : Adds (up (up (up Call.taken))) (port (F.mailPorts.start j x a) >>= fun b =>
          (pure (b, k b) : F.Code _ _ _)) S fun r S' => ∀ y ∈ S', y ∈ S ∨ ∃ z, f (.inr (.start j x)) r.1 = some z ∧ Sum.inl z = y := by
        rintro (_ | r)
        · exact fun y hy => .inl (by simpa [up, Call.taken] using hy)
        · exact fun y hy => (by simpa [up, Call.taken] using hy : y = .inl x ∨ y ∈ S).symm.imp_right fun e => ⟨x, hf .., e.symm⟩
      simp only [hosting, turn]
      generalize (if dealer then some key else none : Option KeyOnly.Key) = dl
      split
      · split
        · exact fun _ h => .inl h
        · split
          exacts [fun a => one a _, one 0 _]
      · exact fun _ h => .inl h
    · have := calls_hosting (o := isStart) C C' N ν dealer F.mailPorts (c := fun | .inr (.start ..) => true | _ => false) (fun _ _ => Calls.call_zero rfl _)
        (fun _ _ => Calls.call_zero rfl _) (fun _ => Calls.call_zero rfl _) (fun _ _ _ => Calls.call_one _) (by rintro (_ | _ | _) <;> exact Calls.call_zero rfl _) key c s
      refine id_map (hosting C C' N F.mailPorts dealer ν key c s) ▸ (Adds.quiet (o := marked isStart) ?_ (this.mono ?_) S).map fun _ _ e _ h => .inl (e ▸ h)
      · rintro (((c | _) | _) | _) r e <;> first | rfl | exact q c r e
      · rcases c with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;> first | exact le_rfl | exact (e ⟨_, _, rfl⟩).elim
  · refine id_map (ending r.1 r.2) ▸ (Adds.quiet (o := Sum.elim isStart fun _ => false) ?_ (calls_ending ..) S).map fun _ _ e => e ▸ hS
    rintro (c | _) r e <;> first | rfl | exact q c r e

end LargeTables.Run.Bridging
