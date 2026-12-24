import Rime.Mldsa87.Proof.KeyGeneration.KemCell
open Common Common.Hop
noncomputable section
namespace Rime.Mldsa87.Keygen.Kem
open Classical Function Shared.Games Shared.GamesRime Common
variable {G : Setting} {T : Signer G} {α β Z : Type} {V : Z → Type} (C' : PieceSet G) (ld : Party G)
theorem avoids_bind {S : Z → Prop} {p : Prog Z V α} {f : α → Prog Z V β} (h : Avoids S p) (h' : ∀ a, Avoids S (f a)) :
    Avoids S (p >>= f) := calls_add (m := 0) h h'
theorem avoids_map {S : Z → Prop} {p : Prog Z V α} (f : α → β) : Avoids S (f <$> p) ↔ Avoids S p := by
  induction p with
  | ret a => exact .rfl
  | draw p k ih => exact forall₂_congr fun b _ => ih b
  | ask z k ih => exact and_congr_right' (forall_congr' fun v => by rw [Nat.zero_sub]; exact ih v)
theorem avoids_call {S : Z → Prop} {z : Z} (h : ¬ S z) : Avoids S (call z : Prog Z V _) := calls_call z (by simp [h])
theorem avoids_ask {S : Z → Prop} {z : Z} {k : V z → Prog Z V α} (h : ¬ S z) (u : ∀ v, Avoids S (k v)) : Avoids S (.ask z k) :=
  avoids_bind (p := call z) (avoids_call h) u
theorem avoids_blank (S : Z → Prop) (d : (z : Z) → V z) (p : Prog Z V α) : Avoids S (p.via (blank S d)) := avoids_via (fun z => by
  unfold blank; split_ifs with c
  · trivial
  · exact avoids_call c) p
theorem avoids_of_map {S : Z → Prop} {d : (z : Z) → V z} {p : Prog Z V α} {p' : Prog Z V β} {f : α → β}
    (h : f <$> p.via call = p'.via (blank S d)) : Avoids S p := by
  rw [← via_call p, ← avoids_map f, h]; exact avoids_blank ..
def some' (z : Ora T ⊕ Cell G) : Below T z := (laws Ora.law Cell.law z).support_nonempty.some
theorem blank_off {S : Z → Prop} {d : (z : Z) → V z} {z : Z} (h : ¬ S z) : call z = blank S d z := (if_neg h).symm
theorem verdict_via {Z' : Type} {V' : Z' → Type} (r : (z : Z) → Prog Z' V' (V z)) (c : Win) (hash : Bytes → Prog Z V Out) (k l a b d e) :
    (verdict T c hash k l a b d e).via r = verdict T c (fun y => (hash y).via r) k l a b d e := by
  have p (y : Bytes) (m : Bytes) : (pointOf hash k m y).via r = pointOf (fun y => (hash y).via r) k m y := by
    unfold pointOf; cases Strong.sigDecode y
    · rfl
    · simp [verify, recompute, digest]
  simp only [verdict, Hop.via_bind, Hop.via_pure, p]
theorem last_via {ρ ρ' : Route T V} (h : ∀ z, ρ (.inl z) = ρ' (.inl z)) (c : Win) (o s) :
    (boxLast c o s).via ρ = (boxLast c o s).via ρ' := by
  unfold boxLast; split_ifs
  · rfl
  · rfl
  split
  · simp only [verdict_via, base, Common.via_call, h]
  · rfl
theorem avoids_verdict {S : Ora T ⊕ Cell G → Prop} (h : ∀ z, ¬ S (.inl z)) (c : Win) (o s) : Avoids S (boxLast (T := T) c o s) :=
  avoids_of_blank (d := some') (last_via (fun z => blank_off (h z)) c o s)
def Coins : Ora T ⊕ Cell G → Prop | .inr (.enc ..) | .inr (.key ..) => True | _ => False
theorem pair_three {ρ ρ' : Route T V} {s : Box' T} (n : Near' ρ ρ' 3 3 s) (a j W i) :
    Like ρ ρ' id (pairOf 3 s a j W i) (pairOf 3 (put s.sent s) a j W i) := (Like.got _).both fun _ => .up (via_base n _)
theorem tries_three {ρ ρ' : Route T V} {s : Box' T} (n : Near' ρ ρ' 3 3 s) :
    Like ρ ρ' (putBoth s.sent) (act C' ld 3 s .tries) (act C' ld 3 s .tries) :=
  (Like.must .rfl).both fun _ => (like_starOf s.sent _).both fun _ => (Like.got _).both fun _ =>
    (like_dealOf s.sent n ..).both fun _ => (Like.up (via_base n _)).both fun _ => (like_triesOf C' n ..).both fun _ => .pure rfl
theorem three_like {ρ ρ' : Route T V} {s : Box' T} (n : Near' ρ ρ' 3 3 s) (root : ∀ a, ρ (.inr (.root a)) = ρ' (.inr (.root a)))
    (x : Op T) (px : Easy x ∨ x = .tries) : putBoth s.sent <$> (answer C' ld 3 x s).via ρ = (answer C' ld 3 x s).via ρ' := by
  rcases px with px | rfl
  · exact answer_like C' ld n (act_like C' ld n (helps_low n (by decide) root (fun _ _ => rfl) (pair_three n)) x px)
  · exact answer_like C' ld n (tries_three C' ld n)
theorem rest_like {ρ ρ' : Route T V} {s : Box' T} (n : Near' ρ ρ' 3 3 s) (m a j W y c) :
    Like ρ ρ' id (sendRest C' ld s m a j W y c) (sendRest C' ld s m a j W y c) :=
  (pair_three (s := { s with sent := update s.sent a (update (s.sent a) j (some (c.1, c.2, W))) }) (n.move fun _ => id) ..).both fun _ => .ite .rfl
    (fun _ => ((dealOf_like n _ ..).map fun _ => rfl).both fun _ => (Like.up (via_base n _)).both fun _ => (Like.up (via_base n _)).both fun _ => .pure rfl)
    fun _ => (Like.up (via_base n _)).both fun _ => (Like.up (via_base n _)).both fun _ => .pure rfl
theorem near_coins (s : Box' T) : Near' call (blank Coins some') 3 3 s :=
  ⟨fun _ => blank_off id, fun c h => blank_off fun u => by cases c <;> first | exact u | exact h trivial, fun _ _ _ => blank_off id, le_rfl, fun _ _ _ => .rfl⟩
theorem avoids_like {S : Ora T ⊕ Cell G → Prop} {p : Act T α} (h : Like call (blank S some') id p p) : Avoids S p.run := avoids_of_map h
theorem kem_avoids (e : Enc T) (s : Box' T) (x : Op T) (n : ∀ a j W y, x ≠ .send a j W y) : Avoids Coins ((kemAnswer C' ld x s).via (kemBy e)) := by
  have act {x : Op T} (h : Avoids Coins ((kemAct C' ld s x).run.via (kemBy e))) : Avoids Coins ((kemRefuse C' ld s x).via (kemBy e)) := by
    unfold kemRefuse; split_ifs
    · trivial
    · rw [Hop.via_map, avoids_map]; exact h
  cases x
  case send => exact (n _ _ _ _ rfl).elim
  case ek => refine act ?_; simp only [kemAct]; split_ifs; exacts [avoids_ask id fun _ => trivial, trivial]
  case dec => refine act ?_; simp only [kemAct]; split_ifs; exacts [avoids_ask id fun _ => trivial, trivial]
  case take =>
    refine act ?_; simp only [kemAct]
    split
    · split_ifs
      · split
        · simp only [OptionT.run_map, OptionT.run_mk, Hop.via_map, side_by, avoids_map]; exact avoids_like (pair_three (near_coins s) ..)
        · exact avoids_ask id fun _ => avoids_ask id fun _ => trivial
      · trivial
    · trivial
  case tries => exact (side_by e _).symm ▸ avoids_of_map (three_like C' ld (near_coins s) (fun _ => blank_off id) _ (.inr rfl))
  all_goals exact (side_by e _).symm ▸ avoids_of_map (three_like C' ld (near_coins s) (fun _ => blank_off id) _ (.inl trivial))
theorem kem_steps (e : Enc T) (s : Box' T) (x : Op T) : Leaves (fun r => Stepped ld 3 s x r.2) ((kemAnswer C' ld x s).via (kemBy e)) := by
  have act {x : Op T} (h : Gives (fun r => Moves ld 3 s x r.2) (midAct C' ld e s x)) :
      Leaves (fun r => Stepped ld 3 s x r.2) ((kemRefuse C' ld s x).via (kemBy e)) := by
    unfold kemRefuse; split_ifs with c
    · exact .inl rfl
    · rw [Hop.via_map]
      exact leaves_bind h fun
        | none, _ => .inr ⟨fun e => c (.inl e), fun e => c (.inr e), .inl rfl⟩
        | some a, u => .inr ⟨fun e => c (.inl e), fun e => c (.inr e), .inr (u a rfl)⟩
  have map {α β} {P : β → Prop} (p : OptionT (KemLow T) α) {f : α → β} (h : ∀ a, P (f a)) :
      Gives P (OptionT.mk ((f <$> p).run.via (kemBy e))) := by
    rw [OptionT.run_map, Hop.via_map]; exact leaves_map _ fun | none, _, c => nomatch c | some a, _, c => Option.some.inj c ▸ h a
  cases x
  case ek => refine act ?_; simp only [midAct, kemAct]; split_ifs; exacts [map _ fun _ => Keep.easy, .fail]
  case dec => refine act ?_; simp only [midAct, kemAct]; split_ifs; exacts [map _ fun _ => Keep.easy, .fail]
  case take =>
    refine act ?_; simp only [midAct, kemAct]
    split
    · split_ifs; exacts [map _ fun _ => ⟨Keep.easy, rfl⟩, .fail]
    · exact .fail
  case send a j W y =>
    refine act ?_; simp only [midAct, kemAct]
    split
    · split_ifs with c
      · simp only [OptionT.run_bind, OptionT.run_mk, Option.elimM, Hop.via_bind]
        refine leaves_bind (leaves_true _) fun | none, _ => Gives.fail | some k, _ => ?_
        change Leaves _ ((kemSide _).via _)
        rw [side_by]
        change Gives _ (sendRest ..)
        simp only [sendRest]
        repeat' first
          | exact Gives.pure ⟨Keep.easy, c.2.2.1, _, rfl⟩ | refine Gives.any fun _ => ?_ | refine Gives.ite (fun _ => ?_) fun _ => ?_
      · exact .fail
    · exact .fail
  all_goals exact (side_by e _).symm ▸ answer_steps ..
def Unread (s : Box' T) (U : Tab (Below T)) : Prop := ∀ a j, s.sent a j = none → U (.inr (.enc a j)) = none ∧ U (.inr (.key a j)) = none
theorem Unread.keep {s : Box' T} {U U' : Tab (Below T)} (h : Unread s U) (u : ∀ z, Coins z → U' z = U z) : Unread s U' :=
  fun a j e => ⟨(u (.inr (.enc a j)) trivial).trans (h a j e).1, (u (.inr (.key a j)) trivial).trans (h a j e).2⟩
abbrev lawBelow (T : Signer G) := laws (Ora.law (T := T)) (Cell.law (G := G))
def Swaps (e e' : Enc T) : Prop := ∀ k a j U U', U (.inr (.enc a j)) = none → U (.inr (.key a j)) = none →
  U' (.inr (.enc a j)) = none → U' (.inr (.key a j)) = none → Off Coins U U' →
  Cpl (lazyT (lawBelow T) (e k a j) U) (lazyT (lawBelow T) (e' k a j) U') fun r r' => r.1 = r'.1 ∧ Off Coins r.2 r'.2 ∧
    ∀ z, z ≠ .inr (.enc a j) → z ≠ .inr (.key a j) → r.2 z = U z ∧ r'.2 z = U' z
theorem mid_le {e e' : Enc T} (w : Swaps e e') (c : Win) (B : Caller T) : (mid C' ld e c).chance B ≤ (mid C' ld e' c).chance B := by
  refine on_tab (fun s U t U' => s = t ∧ Off Coins U U' ∧ (s.lost ∨ Unread s U ∧ Unread s U')) ?_ ?_
    (fun a s U t U' r => r.1 ▸ off_last (avoids_verdict (fun _ => id) ..) r.2.1) B
  · exact .same _ fun x => .pure ⟨rfl, rfl, fun _ _ => rfl, .inr ⟨fun _ _ _ => ⟨rfl, rfl⟩, fun _ _ _ => ⟨rfl, rfl⟩⟩⟩
  rintro x s U _ U' ⟨rfl, o, i⟩
  by_cases n : ∀ a j W y, x ≠ .send a j W y
  · have q : (kemAnswer C' ld x s).via (kemBy e') = (kemAnswer C' ld x s).via (kemBy e) := by
      cases x
      case send => exact (n _ _ _ _ rfl).elim
      case ek => simp only [kemAnswer, kemRefuse, kemAct]; split_ifs <;> rfl
      case dec => simp only [kemAnswer, kemRefuse, kemAct]; split_ifs <;> rfl
      case take =>
        simp only [kemAnswer, kemRefuse, kemAct]
        repeat' split
        all_goals first | rfl | simp only [OptionT.run_map, OptionT.run_mk, Hop.via_map, side_by]
      all_goals exact (side_by ..).trans (side_by ..).symm
    rw [q]
    refine ((off (kem_avoids C' ld e s x n) o).left (leaves_of_path (kem_steps C' ld e s x))).mono fun r r' ⟨⟨a, b, d⟩, f⟩ =>
      ⟨a ▸ rfl, a ▸ rfl, b, ?_⟩
    rcases i with i | i
    · rcases f with f | f
      · exact .inl (f ▸ i)
      · exact (f.1 i).elim
    · have := stepped_sent ld s f n
      exact .inr ⟨fun a j u => (i.1.keep fun z c => (d z c).1) a j (this ▸ u), fun a j u => (i.2.keep fun z c => (d z c).2) a j (this ▸ u)⟩
  simp only [ne_eq, not_forall, not_not] at n
  obtain ⟨a, j, W, y, rfl⟩ := n
  simp only [kemAnswer, kemRefuse, kemAct]
  split_ifs with l
  · exact .pure ⟨rfl, rfl, o, i⟩
  have i := i.resolve_left fun u => l (.inl u)
  split
  swap
  · exact .pure ⟨rfl, rfl, o, .inl rfl⟩
  split_ifs with v
  swap
  · exact .pure ⟨rfl, rfl, o, .inl rfl⟩
  rename_i m n _ _
  simp only [OptionT.run_bind, OptionT.run_mk, Option.elimM, Hop.via_bind, Hop.via_map, Common.via_call, kemBy, lazyT_map, lazyT_bind,
    LawfulMonad.bind_assoc, bind_map_left, Option.elim, side_by]
  refine Cpl.map ((off (S := Coins) (avoids_call id) o).bind fun r r' ⟨a₁, o₁, d₁⟩ => ?_)
  rw [← a₁]
  have i₁ := i.1.keep fun z c => (d₁ z c).1; have i₂ := i.2.keep fun z c => (d₁ z c).2
  refine (w _ a j r.2 r'.2 (i₁ a j v.2.2.1).1 (i₁ a j v.2.2.1).2 (i₂ a j v.2.2.1).1 (i₂ a j v.2.2.1).2 o₁).bind fun q q' ⟨a₂, o₂, d₂⟩ => ?_
  rw [← a₂]
  have g : Gives (fun r => r.2.sent = update s.sent a (update (s.sent a) j (some (q.1.1, q.1.2, W)))) (sendRest C' ld s m a j W y q.1) := by
    simp only [sendRest]
    repeat' first | exact Gives.pure rfl | refine Gives.any fun _ => ?_ | refine Gives.ite (fun _ => ?_) fun _ => ?_
  refine ((off (avoids_like (rest_like C' ld (near_coins s) ..)) o₂).left (leaves_of_path g)).mono fun u u' ⟨⟨a₃, o₃, d₃⟩, f⟩ =>
    ⟨a₃ ▸ rfl, a₃ ▸ rfl, o₃, ?_⟩
  cases k : u.1 with
  | none => exact .inl rfl
  | some k' =>
    have f := f k' k
    have key (a' j') (z : (k'.2).sent a' j' = none) : s.sent a' j' = none ∧ ¬ (a' = a ∧ j' = j) := by
      rw [f] at z
      by_cases c : a' = a
      · subst c
        by_cases c' : j' = j
        · subst c'; simp at z
        · exact ⟨by simpa [update_of_ne c'] using z, fun h => c' h.2⟩
      · exact ⟨by simpa [update_of_ne c] using z, fun h => c h.1⟩
    have e₁ (a' j') (z : ¬ (a' = a ∧ j' = j)) := d₂ (.inr (.enc a' j')) (by simpa using z) nofun
    have e₂ (a' j') (z : ¬ (a' = a ∧ j' = j)) := d₂ (.inr (.key a' j')) nofun (by simpa using z)
    refine .inr ⟨fun a' j' z => ?_, fun a' j' z => ?_⟩ <;> obtain ⟨z, z'⟩ := key a' j' z
    · rw [(d₃ (.inr (.enc a' j')) trivial).1, (d₃ (.inr (.key a' j')) trivial).1, (e₁ _ _ z').1, (e₂ _ _ z').1]; exact i₁ _ _ z
    · rw [(d₃ (.inr (.enc a' j')) trivial).2, (d₃ (.inr (.key a' j')) trivial).2, (e₁ _ _ z').2, (e₂ _ _ z').2]; exact i₂ _ _ z
end Rime.Mldsa87.Keygen.Kem
