import Graupel.Moves.Proof.RareSane
/-! # Bets on hidden keys

Each hidden key is the XOR of values that lie in the first draw or in the tables. A note lists these values beside each read
under a hidden key. A bet names the first of them and the XOR of two keys, and it is won if this XOR is zero. -/
noncomputable section
namespace Graupel.Reshare.Moves.Rare
open Classical Finset Common Common.Hop
open Function hiding eval
variable {L : Line} {kem : Kem}

theorem xor_val (x y : Fin 256) : (x ^^^ y).val = x.val ^^^ y.val := Nat.mod_eq_of_lt (Nat.xor_lt_two_pow (n := 8) x.2 y.2)
theorem xor_comm (a b : Key) : xor (n := 32) a b = xor b a := funext fun i => Fin.ext (by rw [xor, xor, xor_val, xor_val, Nat.xor_comm])
theorem xor_assoc (a b c : Key) : xor (n := 32) (xor a b) c = xor a (xor b c) :=
  funext fun i => Fin.ext (by simp only [xor, xor_val, Nat.xor_assoc])
theorem xor_self (a : Key) : xor (n := 32) a a = 0 := funext fun i => Fin.ext (by rw [xor, xor_val]; exact Nat.xor_self _)
theorem xor_zero (a : Key) : xor (n := 32) a 0 = a := funext fun i => Fin.ext (by rw [xor, xor_val]; exact Nat.xor_zero _)
/-- A value of the first draw or of the tables, with the machines whose corruption shows it. -/
abbrev Aim (L : Line) (kem : Kem) := Early L ⊕ Spot L kem.CT
def ends : Aim L kem → Seat L × Seat L
  | .inl (.inl s) | .inr (.own (.inr s)) => (s, s)
  | .inl (.inr (i, j)) => ((0, i), 0, j)
  | .inr (.own (.inl (.inr h, _))) => h.ends
  | _ => ((0, 0), 0, 0)
/-- The names of the keys that the value may enter. -/
def Names : Aim L kem → Label L kem.CT → Prop
  | .inl (.inl s), h => h = .hk s
  | .inl (.inr (i, j)), h => h = if i = j then .coin (0, i) none else .pair 0 none i j
  | .inr (.own (.inr s)), h => ∃ o, h = .coin s (some o)
  | .inr (.own (.inl (.inr (.capsule _ a b), .pair m n tid lo hi))), h => h = if m < n then .link tid lo hi a b else .link tid lo hi b a
  | .inr (.own (.inl (.inr (.link _ _ _ a b), .stored rid i j))), h => h = .pair a.1 (some rid) i j ∧ (h.ends = (a, b) ∨ h.ends = (b, a))
  | _, _ => False
variable {z : Aim L kem} {h h' : Label L kem.CT} {l l' : List (Mark L kem.CT)} {δ k d : Key} {x τ : PrfIn kem.CT}
theorem Names.ends (a : Names z h) : h.ends = ends z ∨ h.ends = (ends z).swap := by
  unfold Names at a
  split at a
  · exact .inl (a ▸ rfl)
  · subst a; split; exacts [.inl (‹_ = _› ▸ rfl), .inl rfl]
  · obtain ⟨_, rfl⟩ := a; exact .inl rfl
  · subst a; split; exacts [.inl rfl, .inr rfl]
  · exact a.2
  · exact a.elim
theorem Names.unique (a : Names z h) (b : Names z h') : h = h' ∨ ∃ s o o', h = .coin s (some o) ∧ h' = .coin s (some o') := by
  unfold Names at a
  split at a
  · exact .inl (a.trans b.symm)
  · exact .inl (a.trans b.symm)
  · exact let ⟨o, a⟩ := a; let ⟨o', b⟩ := b; .inr ⟨_, o, o', a, b⟩
  · exact .inl (a.trans b.symm)
  · exact .inl (a.1.trans b.1.symm)
  · exact a.elim
/-- The value is half of a pair key, and a capsule that was sent gives one of its two numbers another machine. -/
def Contra (l : List (Mark L kem.CT)) (z : Aim L kem) : Prop := ∃ c a b m n tid lo hi, z = .inr (cell (.capsule c a b) (.pair m n tid lo hi)) ∧
  ∃ s r me k d, .aimed s r me k tid d ∈ l ∧ ∃ p ∈ [(me, s), (k, d)], ∃ q ∈ [(m, a), (n, b)], p.1 = q.1 ∧ p.2 ≠ q.2
/-- If the value is half of a pair key, its capsule was sent with these numbers. -/
def Aimed (l : List (Mark L kem.CT)) (z : Aim L kem) : Prop := ∀ c a b m n tid lo hi, z = .inr (cell (.capsule c a b) (.pair m n tid lo hi)) → ∃ r, .aimed a r m n tid b ∈ l
/-- The value is still hidden, and no call was odd. -/
structure Live (l : List (Mark L kem.CT)) (z : Aim L kem) : Prop where
  even : .odd ∉ l
  left : .fell (ends z).1 ∉ l
  right : .fell (ends z).2 ∉ l
  named : ∃ h, Names z h
  fits : ¬ Contra l z
theorem Live.mono (a : Live l z) (i : ∀ e ∈ l', (e = .odd ∨ (∃ s, e = .fell s) ∨ ∃ s r me k tid d, e = .aimed s r me k tid d) → e ∈ l) :
    Live l' z := ⟨fun m => a.even (i _ m (.inl rfl)), fun m => a.left (i _ m (.inr (.inl ⟨_, rfl⟩))),
  fun m => a.right (i _ m (.inr (.inl ⟨_, rfl⟩))), a.named, fun ⟨c, b, b', m, n, tid, lo, hi, e, s, r, me, k, d, j, p⟩ =>
    a.fits ⟨c, b, b', m, n, tid, lo, hi, e, s, r, me, k, d, i _ j (.inr (.inr ⟨_, _, _, _, _, _, rfl⟩)), p⟩⟩
theorem Live.shut (a : Live l z) (n : Names z h) : Shut l h := by
  rcases n.ends with e | e <;> rw [Shut, e]; exacts [⟨a.left, a.right⟩, ⟨a.right, a.left⟩]

/-! ## Notes and bets -/
/-- A mark with the values that enter its key. -/
abbrev Note (L : Line) (kem : Kem) := Mark L kem.CT × List (Aim L kem)
/-- A read under a hidden key of this class, and a read of the public table. -/
def claim : Mark L kem.CT → Option (Label L kem.CT × Key × PrfIn kem.CT)
  | .event (.used h k x true) => if ¬ Sealed h ∧ ¬ Coined x then some (h, k, x) else none
  | _ => none
def query : Mark L kem.CT → Option (Key × PrfIn kem.CT) | .event (.asked k x) => some (k, x) | _ => none
/-- A name with its key and the values in it. -/
abbrev Owner (L : Line) (kem : Kem) := Label L kem.CT × Key × List (Aim L kem)
def New (h : Label L kem.CT) (o : List (Owner L kem)) : Prop := (∀ b ∈ o, b.1 ≠ h) ∧ o.length < 2
/-- The first two names under which inputs that go with τ were read. -/
def owners (τ : PrfIn kem.CT) : List (Note L kem) → List (Owner L kem)
  | [] => []
  | a :: t => (claim a.1).elim (owners τ t) fun y =>
      if tagOf y.2.2 = τ ∧ New y.1 (owners τ t) then (y.1, y.2.1, a.2) :: owners τ t else owners τ t
/-- The keys at which the public table was read on such inputs. -/
def asks (τ : PrfIn kem.CT) (t : List (Note L kem)) : List Key :=
  t.filterMap fun a => (query a.1).bind fun y => if tagOf y.2 = τ then some y.1 else none
def bet (c : List (Aim L kem)) (d : Key) : List (Aim L kem × Key) := (c.head?.map (·, d)).toList
/-- A read of the public table meets the names of its input. A new name meets the earlier reads and the other name. -/
def raw (a : Note L kem) (t : List (Note L kem)) : List (Aim L kem × Key) :=
  ((query a.1).elim [] fun y => (owners (tagOf y.2) t).flatMap fun o => bet o.2.2 (xor y.1 o.2.1)) ++
  (claim a.1).elim [] fun y => if New y.1 (owners (tagOf y.2.2) t) then (asks (tagOf y.2.2) t).flatMap (fun k => bet a.2 (xor k y.2.1)) ++
    (owners (tagOf y.2.2) t).flatMap fun o => if ∀ z ∈ a.2.head?, z ∉ o.2.2 then bet a.2 (xor y.2.1 o.2.1) else [] else []
def wagers : List (Note L kem) → List (Aim L kem × Key)
  | [] => []
  | a :: t => (raw a t).filter (fun b => Live (t.map (·.1)) b.1) ++ wagers t
variable {a : Note L kem} {t N N' : List (Note L kem)} {c : List (Aim L kem)}
theorem mem_bet : (z, k) ∈ bet c d ↔ c.head? = some z ∧ k = d := by cases c <;> simp [bet, eq_comm]
theorem claim_some {e : Mark L kem.CT} {y} : claim e = some y ↔ e = .event (.used y.1 y.2.1 y.2.2 true) ∧ ¬ Sealed y.1 ∧ ¬ Coined y.2.2 := by
  refine ⟨fun o => ?_, fun ⟨o, p⟩ => by rw [o]; exact if_pos p⟩
  unfold claim at o
  split at o
  · split at o <;> cases o; exact ⟨rfl, ‹_›⟩
  · cases o
theorem query_some {e : Mark L kem.CT} {y} : query e = some y ↔ e = .event (.asked y.1 y.2) := by
  refine ⟨fun o => ?_, fun o => by rw [o]; rfl⟩
  unfold query at o
  split at o <;> cases o; rfl
theorem wagers_suffix (i : t <:+ N) {b} (m : b ∈ wagers t) : b ∈ wagers N := by
  obtain ⟨p, rfl⟩ := i
  induction p with
  | nil => exact m
  | cons a p ih => exact List.mem_append_right _ ih
theorem wagers_live {b} (p : List (Note L kem)) (m : b ∈ wagers (p ++ t)) : b ∈ wagers t ∨ Live (t.map (·.1)) b.1 := by
  induction p with
  | nil => exact .inl m
  | cons a p ih =>
    refine (List.mem_append.1 m).elim (fun m => .inr ?_) ih
    exact (of_decide_eq_true (List.mem_filter.1 m).2).mono fun e j _ => by simp [j]

/-! ## The number of bets -/
theorem owners_length : (owners τ t).length ≤ 2 := by
  induction t with
  | nil => exact Nat.zero_le _
  | cons a t ih =>
    rw [owners]; cases claim a.1; · exact ih
    dsimp only [Option.elim]; split; exacts [‹_ ∧ New _ _›.2.2, ih]
theorem flatMap_length {α β : Type} (l : List α) (f : α → List β) (o : ∀ a, (f a).length ≤ 1) : (l.flatMap f).length ≤ l.length := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.flatMap_cons, List.length_append, List.length_cons]; have := o a; omega
theorem bet_length : (bet c d).length ≤ 1 := by cases c <;> simp [bet]
/-- The names that all reads of the public table in t meet in N. -/
def met (N t : List (Note L kem)) : ℕ := (t.map fun a => (query a.1).elim 0 fun y => (owners (tagOf y.2) N).length).sum
theorem met_le : met N t ≤ 2 * t.countP fun a => (query a.1).isSome := by
  induction t with
  | nil => exact le_rfl
  | cons a t ih =>
    simp only [met, List.map_cons, List.sum_cons, List.countP_cons] at ih ⊢
    cases query a.1; · simpa using ih
    have := owners_length (τ := tagOf ‹Key × _›.2) (t := N)
    simp only [Option.elim_some, Option.isSome_some, if_true]; omega
theorem met_cons {y} (e : claim a.1 = some y) :
    met (a :: N) t = met N t + if New y.1 (owners (tagOf y.2.2) N) then (asks (tagOf y.2.2) t).length else 0 := by
  induction t with
  | nil => simp [met, asks]
  | cons b t ih =>
    simp only [met, asks, List.map_cons, List.sum_cons, List.filterMap_cons] at ih ⊢
    rw [ih]
    rcases query b.1 with _ | u; · simp
    simp only [owners, e, Option.elim, Option.bind_some]
    by_cases o : tagOf u.2 = tagOf y.2.2
    · simp only [o, true_and, if_true]; split <;> simp <;> omega
    · simp only [o, Ne.symm o, false_and, if_false, add_assoc]
theorem raw_length : (raw a N).length ≤ (query a.1).elim 0 (fun y => (owners (tagOf y.2) N).length) +
    (claim a.1).elim 0 fun y => (if New y.1 (owners (tagOf y.2.2) N) then (asks (tagOf y.2.2) N).length else 0) + 1 := by
  rw [raw, List.length_append]
  refine add_le_add ?_ ?_
  · cases query a.1; exacts [le_rfl, flatMap_length _ _ fun _ => bet_length]
  · cases claim a.1; · exact le_rfl
    dsimp only [Option.elim_some]
    split
    · rw [List.length_append]
      refine add_le_add (flatMap_length _ _ fun _ => bet_length) ((flatMap_length _ _ fun _ => ?_).trans (Nat.le_of_lt_succ ‹New _ _›.2))
      split; exacts [bet_length, Nat.zero_le _]
    · exact Nat.zero_le _
theorem wagers_length : (wagers N).length ≤ met N N + N.countP fun a => (claim a.1).isSome := by
  induction N with
  | nil => exact le_rfl
  | cons a N ih =>
    have f := (List.length_filter_le (fun b => decide (Live (N.map (·.1)) b.1)) (raw a N)).trans raw_length
    rw [wagers, List.length_append, List.countP_cons]
    rcases e : claim a.1 with _ | y
    · have s (τ) : owners τ (a :: N) = owners τ N := by rw [owners, e]; rfl
      simp only [met, s, List.map_cons, List.sum_cons, e, Option.elim_none] at ih f ⊢
      omega
    · have q : query a.1 = none := by rw [(claim_some.1 e).1]; rfl
      have s : met (a :: N) (a :: N) = met (a :: N) N := by simp [met, q]
      rw [s, met_cons e]
      simp only [e, q, Option.elim_none, Option.elim_some, Option.isSome_some, if_true] at f ⊢
      omega

/-! ## Two runs that differ in one value -/
/-- The shift of a key with the values c, if the value z moves by δ. -/
def shift (z : Aim L kem) (δ : Key) (c : List (Aim L kem)) : Key := if z ∈ c then δ else 0
/-- Two notes that differ by this shift, or in a record. -/
inductive Kin (z : Aim L kem) (δ : Key) : Note L kem → Note L kem → Prop
  | claim : ∀ h k x c, (z ∈ c → Names z h) → Kin z δ (.event (.used h k x true), c) (.event (.used h (xor k (shift z δ c)) x true), c)
  | same : ∀ e c, (∀ h k x, e ≠ .event (.used h k x true)) → Kin z δ (e, c) (e, c)
  | kept : ∀ s k k' a b b' c, Kin z δ (.kept s k a b, c) (.kept s k' a b', c)
  | recorded : ∀ y y' c, Kin z δ (.event (.recorded y), c) (.event (.recorded y'), c)
variable {a' : Note L kem}
theorem Kin.query (r : Kin z δ a a') : query a'.1 = query a.1 := by cases r <;> rfl
theorem Kin.cells (r : Kin z δ a a') : a'.2 = a.2 := by cases r <;> rfl
theorem Kin.claims (r : Kin z δ a a') : Rare.claim a'.1 = (Rare.claim a.1).map fun y => (y.1, xor y.2.1 (shift z δ a.2), y.2.2) := by
  cases r with
  | claim => simp only [Rare.claim]; split <;> rfl
  | same e c n => rcases o : Rare.claim e with _ | y; exacts [rfl, absurd (claim_some.1 o).1 (n _ _ _)]
  | _ => rfl
theorem kin_mem (r : List.Forall₂ (Kin z δ) N N') {e : Mark L kem.CT} (m : e ∈ N'.map (·.1))
    (o : e = .odd ∨ (∃ s, e = .fell s) ∨ ∃ s r me k tid d, e = .aimed s r me k tid d) : e ∈ N.map (·.1) := by
  induction r with
  | nil => exact m
  | cons r _ ih =>
    refine List.mem_cons.2 ((List.mem_cons.1 m).imp (fun u => ?_) ih)
    cases r <;> first | exact u | (subst u; simp at o)
theorem kin_asks (r : List.Forall₂ (Kin z δ) N N') : asks τ N' = asks τ N := by
  induction r with
  | nil => rfl
  | cons r _ ih => simp only [asks, List.filterMap_cons, r.query] at ih ⊢; rw [ih]
theorem new_map {o : List (Owner L kem)} : New h (o.map fun o => (o.1, xor o.2.1 (shift z δ o.2.2), o.2.2)) ↔ New h o := by
  simp only [New, List.forall_mem_map, List.length_map]
theorem kin_owners (r : List.Forall₂ (Kin z δ) N N') :
    owners τ N' = (owners τ N).map fun o => (o.1, xor o.2.1 (shift z δ o.2.2), o.2.2) := by
  induction r with
  | nil => rfl
  | @cons a a' _ _ r _ ih =>
    simp only [owners, r.claims, r.cells, ih]
    cases claim a.1; · rfl
    simp only [Option.map_some, Option.elim, new_map]
    split <;> rfl
/-- A bet on z in one run is a bet on z in the other, moved by δ. -/
theorem kin_wagers (r : List.Forall₂ (Kin z δ) N N') (m : (z, d) ∈ wagers N) : (z, xor d δ) ∈ wagers N' := by
  induction r with
  | nil => cases m
  | @cons a a' N N' r s ih =>
    refine List.mem_append.2 ((List.mem_append.1 m).imp (fun m => ?_) ih)
    obtain ⟨m, o⟩ := List.mem_filter.1 m
    refine List.mem_filter.2 ⟨?_, decide_eq_true ((of_decide_eq_true o).mono fun e j => kin_mem s j)⟩
    have hd {c : List (Aim L kem)} (e : c.head? = some z) : shift z δ c = δ := if_pos (List.mem_of_mem_head? e)
    simp only [raw, r.query, r.claims, r.cells, kin_owners s, kin_asks s, List.mem_append] at m ⊢
    refine m.imp (fun m => ?_) fun m => ?_
    · rcases e : query a.1 with _ | y <;> simp only [e, Option.elim, List.mem_flatMap, List.mem_map, mem_bet] at m ⊢
      · cases m
      obtain ⟨b, i, u, rfl⟩ := m
      exact ⟨_, ⟨b, i, rfl⟩, u, by rw [hd u, xor_assoc]⟩
    · rcases e : claim a.1 with _ | y <;>
        simp only [e, Option.elim, Option.map_some, Option.map_none, new_map] at m ⊢
      · cases m
      split at m; swap; · cases m
      rw [if_pos ‹_›]
      simp only [List.mem_append, List.mem_flatMap, List.mem_map, mem_bet] at m ⊢
      refine m.imp (fun ⟨k, i, u, v⟩ => ⟨k, i, u, by rw [v, hd u, xor_assoc]⟩) fun ⟨o, i, u⟩ => ⟨_, ⟨o, i, rfl⟩, ?_⟩
      split at u; swap; · cases u
      rename_i n
      obtain ⟨v, rfl⟩ := mem_bet.1 u
      rw [if_pos n, mem_bet, hd v, shift, if_neg (n z v), xor_zero, xor_assoc, xor_assoc, xor_comm δ]
      exact ⟨v, rfl⟩
end Graupel.Reshare.Moves.Rare
