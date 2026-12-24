import Graupel.Moves.Proof.UntilTables
/-! # Across resharing under adaptive corruption: one call to the real and to the hidden stores -/
noncomputable section
namespace Graupel.Reshare.Moves
open Classical Finset Function Common
variable {E : Evaluator} {L : Line} {kem : Kem} {Z σ α : Type} {R : Z → Type} {v w : Vault L kem} {l : List (Mark L kem.CT)}
  {k : Key} {x : PrfIn kem.CT}

theorem coupled_bind {α β α' β' : Type} {Rel : α → β → Prop} {Rel' : α' → β' → Prop} {p p' f f'} (c : Coupled Rel 1 0 p p')
    (c' : ∀ a b, Rel a b → Coupled Rel' 1 0 (f a) (f' b)) : Coupled Rel' 1 0 (p.bind f) (p'.bind f') := by simpa using c.bind c'
theorem coupled_support {α β : Type} {Rel : α → β → Prop} {p p'} (c : Coupled Rel 1 0 p p') :
    Coupled (fun a b => Rel a b ∧ a ∈ p.support ∧ b ∈ p'.support) 1 0 p p' := fun F F' h1 h => by
  have := c (fun a => if a ∈ p.support then F a else 0) (fun b => if b ∈ p'.support then F' b else 1)
    (fun a => by split; exacts [h1 a, zero_le]) fun a b r => by
      split <;> split; exacts [h a b ⟨r, ‹_›, ‹_›⟩, h1 a, zero_le, zero_le]
  rwa [mean_congr p fun a i => if_pos i, mean_congr p' fun b i => if_pos i] at this
theorem coupled_all {α β : Type} {Rel : α → β → Prop} {p : PMF α} {p' : PMF β} (h : ∀ a ∈ p.support, ∀ b ∈ p'.support, Rel a b) :
    Coupled Rel 1 0 p p' :=
  (coupled_support (.of_forall (Rel := fun _ _ => True) p fun _ _ _ => trivial)).mono (fun a b z => h a z.2.1 b z.2.2) le_rfl le_rfl
/-- The stores with more events in the log. -/
def Vault.more (v : Vault L kem) (n : List (Event L kem.CT)) : Vault L kem := { v with log := n ++ v.log }
theorem Vault.more_more (n n') : (v.more n).more n' = v.more (n' ++ n) := by simp only [more, List.append_assoc]
theorem Vault.more_inj {n n'} (e : v.more n = v.more n') : n = n' := List.append_cancel_right (congrArg Vault.log e)
/-- The log has grown, by no record. -/
def Vault.More (v w : Vault L kem) : Prop := ∃ n, w = v.more n ∧ ∀ y, .recorded y ∉ n
/-- The ledger follows the stores. -/
structure Linked (v : Vault L kem) (l : List (Mark L kem.CT)) : Prop where
  log : ∀ e, .event e ∈ l ↔ e ∈ v.log
  fell : ∀ s, .fell s ∈ l ↔ s ∈ v.fallen
  kept : ∀ s k a b, .kept s k a b ∈ l → v.origin s ≠ none ∧ (s ∈ v.fallen → .used (.hk s) k (.coinKey a b) true ∈ v.log)
  joined : ∀ rid, .joined rid ∈ l → v.inner rid ≠ none
theorem Linked.more (a : Linked v l) (n) : Linked (v.more n) (n.map .event ++ l) where
  log e := by simp [Vault.more, a.log]
  fell s := by simpa [Vault.more] using a.fell s
  kept s k b c m := (a.kept s k b c (by simpa using m)).imp id fun z f => List.mem_append_right _ (z f)
  joined rid m := a.joined rid (by simpa using m)
/-- A call of the PRF reads the point of its input. -/
theorem Linked.goes (a : Linked v l) (c : Calm (.event (.asked k x) :: l)) : Goes (.event (.asked k x) :: l) k x (v.shown k x) := by
  rcases e : v.shown k x with _ | h
  · refine ⟨List.mem_cons_self, fun h ⟨y, t, e', m', z⟩ => ?_⟩
    rcases List.mem_cons.1 m' with rfl | m
    · exact z
    have open' : ¬ v.Hidden h := fun o => c.head (.guess (.inl ⟨k, x, h, y, rfl, t, ⟨mt (a.fell _).1 o.1, mt (a.fell _).1 o.2⟩, e', m, z⟩))
    have u : .used h k y true ∈ v.log := by
      unfold Mark.Claims at z
      split at z
      · obtain ⟨rfl, rfl, rfl⟩ := z; exact (a.log _).1 m
      · obtain ⟨rfl, rfl, rfl⟩ := z; exact (a.kept _ _ _ _ m).2 (not_not.1 fun f => open' ⟨f, f⟩)
      · exact z.elim
    simpa [t, open'] using List.findSome?_eq_none_iff.1 e _ u
  · obtain ⟨e', m, z⟩ := List.exists_of_findSome?_eq_some e
    split at z
    · split at z
      · rename_i h' _ y o; cases z
        exact ⟨y, o.2.1, _, List.mem_cons_of_mem _ ((a.log _).2 m), rfl, o.1, rfl⟩
      · cases z
    · cases z

/-! ## Under any means the log only grows -/
section
variable (m : Means L kem R) (G : (z : Z) → σ → PMF (R z × σ)) (s : Seat L) (ek : Seat L → kem.EK)
theorem supply_more (x : Need L kem.CT) (v : Vault L kem) (t : σ) : ∀ r ∈ (lawWith G (supply m s ek x v) t).support, v.More r.1.2 := by
  intro r hr
  rcases x with ⟨u, k, x⟩ | _ | _
  · simp only [supply, Vault.read, Vault.ask] at hr
    split at hr
    · split at hr
      · obtain ⟨_, -, rfl⟩ := mem_lawWith_map.1 hr
        dsimp only; split; exacts [⟨[], rfl, by simp⟩, ⟨[_], rfl, by simp⟩]
      · obtain ⟨_, i, rfl⟩ := mem_lawWith_map.1 hr; obtain ⟨_, -, rfl⟩ := mem_lawWith_map.1 i; exact ⟨[_, _], rfl, by simp⟩
    · obtain ⟨_, i, rfl⟩ := mem_lawWith_map.1 hr; obtain ⟨_, -, rfl⟩ := mem_lawWith_map.1 i; exact ⟨[_], rfl, by simp⟩
  · obtain rfl := mem_lawWith_pure.1 hr; exact ⟨[_], rfl, by simp⟩
  · obtain ⟨_, -, rfl⟩ := mem_lawWith_map.1 hr; exact ⟨[], rfl, by simp⟩
theorem serve_more (p : Prog (Need L kem.CT) Need.Ans α) (v : Vault L kem) (t : σ) :
    ∀ r ∈ (lawWith G (p.serve (supply m s ek) v) t).support, v.More r.1.2 :=
  lawWith_serve_inv (Inv := fun w _ => v.More w) (fun x _ t ⟨n, e, z⟩ r hr => by
    obtain ⟨n', e', z'⟩ := supply_more m G s ek x _ t r hr
    exact ⟨n' ++ n, by rw [e', e, Vault.more_more], by simp [z, z']⟩) p ⟨[], rfl, by simp⟩
end

/-! ## Both stores -/
/-- The table of the PRF, and the tables of hidden keys. -/
abbrev Plain (kem : Kem) := Tab fun z : Key × PrfIn kem.CT => z.2.Ans
abbrev Spots (L : Line) (kem : Kem) := Tab (Spot.Ans (L := L) (CT := kem.CT))
variable {G : (z : Z) → Plain kem → PMF (R z × Plain kem)} {rd : Key → (x : PrfIn kem.CT) → Prog Z R x.Ans}
  (hG : ∀ k x T, lawWith G (rd k x) T = ro (fun z : Key × PrfIn kem.CT => z.2.dist) (k, x) T) {T : Plain kem} {H : Spots L kem}
/-- Both runs end alike, if the ledger stays calm with the new events. -/
def Next (w : Vault L kem) (l : List (Mark L kem.CT)) (r : (α × Vault L kem) × Plain kem) (r' : (α × Vault L kem) × Spots L kem) : Prop :=
  ∃ n, r'.1.2 = w.more n ∧ (Calm (n.map .event ++ l) → r.1 = r'.1 ∧ Tabs w.Inner (n.map .event ++ l) r.2 r'.2)
/-- Marks the read of a new coin key. -/
def Need.coinKey : Need L kem.CT → Bool | .prf _ _ (.coinKey ..) => true | _ => false
include hG
theorem read_both {I r} (t : Tabs I l T H) (n) (g : Calm (n ++ l) → Goes (n ++ l) k x r) :
    Coupled (fun a b => Calm (n ++ l) → a.1 = b.1 ∧ Tabs I (n ++ l) a.2 b.2) 1 0 (lawWith G (rd k x) T)
      (lawWith (ro Spot.law) (spot I k x r).read H) := by
  by_cases c : Calm (n ++ l)
  · exact hG k x T ▸ ((t.append c).read c (g c)).mono (fun _ _ z _ => z) le_rfl le_rfl
  · exact .of_forall _ fun _ _ _ z => absurd z c
theorem ask_next (a : Linked w l) (t : Tabs w.Inner l T H) (n) : Coupled (Next w l) 1 0
    (lawWith G ((w.more n).ask (means rd fun _ _ => rd) k x) T) (lawWith (ro Spot.law) ((w.more n).ask (tabled call) k x) H) := by
  have e : ((w.more n).shown k x).elim ((tabled call).pub k x) ((tabled call).secret (w.more n) · k x) =
      (spot w.Inner k x ((w.more n).shown k x)).read := by
    cases (w.more n).shown k x; exacts [rfl, secret_eq ..]
  have e' : ((w.more n).shown k x).elim ((means (L := L) rd fun _ _ => rd).pub k x) ((means rd fun _ _ => rd).secret (w.more n) · k x) = rd k x := by
    cases (w.more n).shown k x <;> rfl
  rw [Vault.ask, Vault.ask, e, e', lawWith_map, lawWith_map]
  exact .map ((read_both hG t ((Event.asked k x :: n).map .event) (a.more n).goes).mono
    (fun _ _ z => ⟨.asked k x :: n, rfl, fun c => ⟨by rw [(z c).1], (z c).2⟩⟩) le_rfl le_rfl)
variable (s : Seat L) (ek : Seat L → kem.EK)
theorem need_next (a : Linked w l) (t : Tabs w.Inner l T H) {y : Need L kem.CT} (o : y.coinKey = false) : Coupled (Next w l) 1 0
    (lawWith G (supply (means rd fun _ _ => rd) s ek y w) T) (lawWith (ro Spot.law) (supply (tabled call) s ek y w) H) := by
  rcases y with ⟨u, k, x⟩ | _ | _
  · have ask (n) : Coupled (Next w l) 1 0 (lawWith G (Prod.map id id <$> (w.more n).ask (means rd fun _ _ => rd) k x) T)
        (lawWith (ro Spot.law) (Prod.map id id <$> (w.more n).ask (tabled call) k x) H) := by
      rw [lawWith_map, lawWith_map]; exact .map (ask_next hG a t n)
    simp only [supply, Vault.read]
    split
    · split
      · rename_i h _ _
        rw [if_neg (by cases x <;> first | exact Bool.false_ne_true | cases o), secret_eq, lawWith_map, lawWith_map]
        exact .map ((read_both hG (r := some h) t [.event (.used h k x true)] fun _ => ⟨x, rfl, _, List.mem_cons_self, rfl, rfl, rfl⟩).mono
          (fun _ _ z => ⟨[_], rfl, fun c => ⟨by rw [(z c).1], (z c).2⟩⟩) le_rfl le_rfl)
      · exact ask [_]
    · exact ask []
  · exact .pure ⟨[_], rfl, fun c => ⟨rfl, t.append c⟩⟩
  · exact .pure ⟨[], rfl, fun c => ⟨rfl, t⟩⟩
theorem serve_next {p : Prog (Need L kem.CT) Need.Ans α} (o : p.Calls Need.coinKey 0) (a : Linked w l) (t : Tabs w.Inner l T H) :
    Coupled (Next w l) 1 0 (lawWith G (p.serve (supply (means rd fun _ _ => rd) s ek) w) T)
      (lawWith (ro Spot.law) (p.serve (supply (tabled call) s ek) w) H) := by
  induction p generalizing w l T H with
  | ret b => exact .pure ⟨[], rfl, fun _ => ⟨rfl, t⟩⟩
  | draw q f ih => exact coupled_bind (.refl q) fun b _ e => e ▸ ih b (o b) a t
  | ask y f ih =>
    have o' : y.coinKey = false := by have := o.1; revert this; cases y.coinKey <;> simp
    rw [Prog.ask_eq, serve_seq, serve_seq, serve_call, serve_call, lawWith_seq, lawWith_seq]
    exact coupled_bind (need_next hG s ek a t o') fun ⟨r, T'⟩ ⟨⟨b, w'⟩, H'⟩ ⟨n, e, z⟩ => by
      obtain rfl : w' = w.more n := e
      by_cases c : Calm (n.map .event ++ l)
      · obtain ⟨rfl, t'⟩ := z c
        refine (ih b (by simpa using o.2 b) (a.more n) t').mono (fun _ _ ⟨n', e', z'⟩ => ⟨n' ++ n, e'.trans (Vault.more_more ..), ?_⟩) le_rfl le_rfl
        rw [List.map_append, List.append_assoc]; exact z'
      · refine .of_forall _ fun r' hr _ => ?_
        obtain ⟨n', e', -⟩ := serve_more _ _ s ek _ _ _ r' hr
        exact ⟨n' ++ n, e'.trans (Vault.more_more ..), fun c' => absurd (c'.suffix (by simp)) c⟩
/-- The read of a new coin key, beside the marks that follow it. -/
theorem coin_next {b c} (t : Tabs w.Inner l T H) (e) :
    Coupled (fun r r' => ∃ n, r'.1.2 = w.more n ∧ (Calm (.kept s k b c :: e :: (n.map .event ++ l)) →
        s ∉ w.fallen ∧ r.1 = r'.1 ∧ Tabs w.Inner (.kept s k b c :: e :: (n.map .event ++ l)) r.2 r'.2)) 1 0
      (lawWith G (supply (means rd fun _ _ => rd) s ek (.prf .hk k (.coinKey b c)) w) T)
      (lawWith (ro Spot.law) (supply (tabled call) s ek (.prf .hk k (.coinKey b c)) w) H) := by
  simp only [supply, Vault.read, Vault.label]
  split
  · rename_i o
    rw [secret_eq, lawWith_map, lawWith_map]
    exact .map ((read_both hG (r := some (.hk s)) t [.kept s k b c, e] fun _ => ⟨_, rfl, _, List.mem_cons_self, rfl, rfl, rfl⟩).mono
      (fun _ _ z => ⟨[], rfl, fun c => ⟨o.1, by rw [(z c).1], (z c).2⟩⟩) le_rfl le_rfl)
  · refine .of_forall _ fun r' hr _ => ?_
    obtain ⟨_, i, rfl⟩ := mem_lawWith_map.1 hr; obtain ⟨_, -, rfl⟩ := mem_lawWith_map.1 i
    exact ⟨[_, _], rfl, fun z => (z.head (.guess (.inr ⟨_, k, _, _, ⟨rfl, rfl, rfl⟩, rfl, .tail _ (.head _)⟩))).elim⟩
end Graupel.Reshare.Moves
