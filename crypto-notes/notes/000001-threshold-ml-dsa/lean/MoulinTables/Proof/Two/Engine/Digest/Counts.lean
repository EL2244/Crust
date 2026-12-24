import MoulinTables.Proof.Two.Engine.Digest.CountTools

/-! # The calls of the game on digests and of its translator, in two rounds -/
noncomputable section
namespace MoulinTables.Two.Run.Hashing
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting SeedEngine.Specified Opened Forest
open _root_.MoulinTables.Two.Wire _root_.MoulinTables.Two.Run.Frame Digests Layer
open MoulinTables.Run
open Count (free_each free_pads free_parts free_bare free_streams free_accepts free_hashed turn_spent handed spent_top spent_ask unread unread_first falls stock_falls)
variable {p : Profile} {F : Frame p} {C : Finset p.Party} {C' : Sets p.Party p.f} {V : Build (F.setting C C')} {L : Layers V} {G : Digests L} {α β : Type}

/-- The moves of the game on keys. -/
abbrev OnKeys (L : Layers V) := Bytes ⊕ {x : F.Turn C C' L.Post // L.Allows x}
/-- A mark on the moves of the game on keys, read on the moves of the game on digests. -/
def lifted (o : OnKeys L → Bool) : Bytes ⊕ Digests.Move L → Bool
  | .inl z => o (.inl z) | .inr (.inl x) => o (.inr ⟨x.1, x.2.1⟩) | .inr (.inr (.inl _)) => false
  | .inr (.inr (.inr (j, n, i, _))) => o (.inr ⟨.show j n i 0, trivial⟩)
theorem of_plain {o : OnKeys L → Bool} {P : G.Player α} {n : ℕ} (h : (G.plain P).Calls o n) : P.Calls (lifted o) n := by
  induction P generalizing n with
  | ret a => trivial
  | draw l k ih => exact fun b => ih b (h b)
  | ask x k ih =>
    rcases x with z | x | z | ⟨j, m, i, d⟩
    exacts [⟨h.1, fun r => ih r (h.2 r)⟩, ⟨h.1, fun r => ih r (h.2 r)⟩, ⟨Nat.zero_le _, fun r => ih r (h r)⟩, ⟨h.1, fun r => ih r (h.2 r)⟩]

/-! ## The translator -/
theorem spent_dite {Q : Type} {R : Q → Type} {w : Q → ℕ} {c : Prop} [Decidable c] {x : c → Prog Q R α} {y : ¬ c → Prog Q R α} {m : ℕ}
    (hx : ∀ h, (x h).Spent w m) (hy : ∀ h, (y h).Spent w m) : (dite c x y).Spent w m := by
  split; exacts [hx _, hy _]
theorem undigested_calls {P : G.Player α} {o : OnKeys L → Bool} {n r : ℕ} (t : ℕ) (h : (G.plain P).Calls o n)
    (hr : P.Calls (fun | .inr (.inr (.inl _)) => true | _ => false) r)
    (shown : ∀ j m i k, o (.inr ⟨.show j m i k, trivial⟩) → o (.inr ⟨.show j m i 0, trivial⟩))
    (hash : ∀ z, (o (.inr ⟨.hash z, trivial⟩)).toNat ≤ t) (plus : ∀ κ l i, (o (.inr ⟨.late (.plus κ l i), trivial⟩)).toNat ≤ t)
    (pad : ∀ z, (o (.inr ⟨.engine (.inr z), trivial⟩)).toNat ≤ t) : (G.undigested P).Calls o (n + t * r) := by
  refine Spend.calls (Spend.aside _ (Spend.map (Spend.serve ?_ (Spend.add (.of_calls (of_plain h)) (Spend.times t hr)) _)))
  rintro (z | ⟨x, hx⟩ | ⟨y | u, ds⟩ | ⟨j, m, i, d⟩) s
  · exact Spend.map (Spend.call le_self_add)
  · cases x
    case late x => cases x <;> exact Spend.map (Spend.call le_self_add)
    all_goals exact Spend.map (Spend.call le_self_add)
  · exact Spend.map (Spend.call (Nat.zero_le _))
  · have e {k : ℕ} (a : k ≤ t) : k ≤ false.toNat + t * true.toNat := by simpa using a
    rcases u with i | ⟨i, j⟩ | ⟨κ, i⟩ | ⟨k, _ | _, a⟩
    · exact Spend.map (spent_dite (fun _ => Spend.call (e (hash _))) fun _ => Spend.call (Nat.zero_le _))
    · exact Spend.map (spent_dite (fun _ => Spend.call (e (hash _))) fun _ => Spend.call (Nat.zero_le _))
    · exact Spend.map (Spend.ite (spent_dite (fun _ => Spend.map (Spend.call (e (plus ..)))) fun _ => Spend.call (Nat.zero_le _)) trivial)
    · exact Spend.map (spent_dite (fun _ => Spend.map (Spend.call (e (pad _)))) fun _ => Spend.call (Nat.zero_le _))
    · exact Spend.map (spent_dite (fun _ => Spend.map (Spend.call (e (pad _)))) fun _ => Spend.call (Nat.zero_le _))
  · exact Spend.map (spent_dite (fun _ => Spend.call ((Bool.toNat_le_toNat (shown _ _ _ _)).trans le_self_add)) fun _ => trivial)
theorem counted : Counted := fun p F C C' V L G α P c q r h =>
  ⟨by simpa using undigested_calls 0 h.1.h h.2 (fun _ _ _ _ e => e) (fun _ => le_rfl) (fun _ _ _ => le_rfl) fun _ => le_rfl,
    by simpa using undigested_calls 1 h.1.h' h.2 (fun _ _ _ _ e => e) (fun _ => le_rfl) (fun _ _ _ => Nat.zero_le _) fun _ => Nat.zero_le _,
    by simpa using undigested_calls 0 h.1.raw h.2 (fun _ _ _ _ e => e) (fun _ => le_rfl) (fun _ _ _ => le_rfl) fun _ => le_rfl,
    by simpa using undigested_calls 0 h.1.fn h.2 (fun _ _ _ _ e => e) (fun _ => le_rfl) (fun _ _ _ => le_rfl) fun _ => le_rfl,
    by simpa using undigested_calls 0 h.1.steps h.2 (fun _ _ _ _ e => e) (fun _ => le_rfl) (fun _ _ _ => le_rfl) fun _ => le_rfl,
    by simpa using undigested_calls 1 h.1.moves h.2 (fun _ _ _ _ e => e) (fun _ => Nat.zero_le _) (fun _ _ _ => le_rfl) fun _ => Nat.zero_le _,
    by simpa using undigested_calls 0 h.1.items h.2 (fun _ _ _ _ e => e) (fun _ => le_rfl) (fun _ _ _ => le_rfl) fun _ => le_rfl,
    fun o => by simpa using undigested_calls 0 (h.1.setup o) h.2 (fun _ _ _ _ e => e) (fun _ => le_rfl) (fun _ _ _ => le_rfl) fun _ => le_rfl,
    by simpa using undigested_calls 1 h.1.own h.2 (fun _ _ _ _ e => e) (fun _ => Nat.zero_le _) (fun _ _ _ => Nat.zero_le _) fun _ => le_rfl⟩

/-! ## The game -/
variable (o : V.Call → Bool)
/-- The mark, on the calls of code on keys and of code on digests. -/
def onKeys : Big L → ℕ | .inl (.inl (.inl c)) => (o c).toNat | _ => 0
@[inherit_doc onKeys] def onDigests : ((L.Call ⊕ Digests.Ask L) ⊕ Bytes) ⊕ Wire.Table F.R → ℕ | .inl (.inl (.inl (.inl c))) => (o c).toNat | _ => 0
theorem free_digests {Tag D Q : Type} {R : Q → Type} {w : Q → ℕ} {h : Tag → List D → Prog Q R D} (e : ∀ t ds, (h t ds).Spent w 0) (f : Forest Tag) :
    (f.digests h).Spent w 0 := by
  induction f with
  | nil => trivial
  | cons t b r ih ih' => exact Spend.zero ih fun _ => Spend.zero (e ..) fun _ => Spend.map ih'
theorem free_ask (z : Digests.Ask L) (m : ℕ) : (G.ask z).Spent (onDigests o) m := ⟨Nat.zero_le _, fun _ => trivial⟩
theorem free_upon (u : Use L) (f : Forest F.Tag) : (G.upon u f).Spent (onDigests o) 0 :=
  Spend.zero (free_digests (fun t ds => free_ask (G := G) o (.inl t, ds) 0) f) fun _ => free_ask o _ 0
theorem route_spent (c : Big L) : (G.route c).Spent (onDigests o) (onKeys o c) := by
  rcases c with ((c | z) | z) | z
  · exact ⟨le_rfl, fun _ => trivial⟩
  · rcases z with ⟨k, a | l | v, b⟩ | _ | _ | _
    case pad.list | pad.step => exact Spend.map (free_upon o ..)
    all_goals exact ⟨le_rfl, fun _ => trivial⟩
  · exact ⟨le_rfl, fun _ => trivial⟩
  · rcases z with z | _ | _ | _ | _ | _ | _
    · cases z
      case body | lock => exact free_upon o ..
      all_goals exact ⟨le_rfl, fun _ => trivial⟩
    all_goals exact ⟨le_rfl, fun _ => trivial⟩
theorem free_shifted (x : Two.Code p α) : (G.shifted x).Spent (onDigests o) 0 := by
  refine Spend.via (w := fun _ => 0) ?_ (Spend.none _ (fun _ => rfl) 0)
  rintro (z | z)
  · exact ⟨le_rfl, fun _ => trivial⟩
  · cases z
    case plus => exact free_upon o ..
    all_goals trivial
theorem free_send (m k j chals t A y l) : (L.send m k j chals t A y l).Spent (onKeys o) 0 :=
  Spend.zero (free_pads (fun z => spent_ask z le_rfl) ..) fun _ => Spend.zero (free_bare (fun _ => rfl) ..) fun _ =>
    Spend.zero (free_streams (fun _ => rfl) ..) fun _ => trivial
/-- A step that leaves the keys as they are. -/
theorem mapped {γ δ ρ : Type} {x : G.Code γ} {a m n : ℕ} (e : x.Spent (onDigests o) a) (φ : γ → ρ × St L) (k : L.Rings) (hφ : ∀ y, (φ y).2.2 = k)
    {f : ρ × St L → G.Code δ} (hf : ∀ r, (f r).Spent (onDigests o) (m + n * unread r.2.2)) : (φ <$> x >>= f).Spent (onDigests o) (a + m + n * unread k) :=
  stock_stays (Φ := fun r => n * unread r.2.2) (Spend.map e) (Local.leaves_map (P := fun r : ρ × St L => n * unread r.2.2 ≤ n * unread k) _ fun y => by rw [hφ]) hf
variable {o} {c : OnKeys L → Bool} (N t : ℕ)
  (store : ∀ k l v y, o (.inl (.inr (.run (.store k l v y)))) = false) (result : ∀ j n, o (.inl (.inr (.run (.result j n)))) = false)
  (draw : ∀ j, o (.inl (.inr (.draw j (V.beside j)))) → c (.inr ⟨.draw j, trivial⟩))
  (start : ∀ j x, o (.inl (.inr (.run (.start j x ())))) → c (.inr ⟨.start j x, trivial⟩))
  (pass : ∀ (z : V.Post) e, o z.call → c (.inr ⟨.engine (.inl z), e⟩)) (reads : ∀ j a x, (o (.inl (.inr (.stream j a x)))).toNat ≤ t)
include store result draw start pass reads
theorem turn_stock (key : Key) (x : F.Turn C C' L.Post) (hx : Digests.Allows L x) (s : St L) (m : ℕ) {γ : Type} (f : _ → G.Code γ)
    (hf : ∀ r, (f r).Spent (onDigests o) (m + t * p.N * unread r.2.2)) :
    (G.turn N key x s >>= f).Spent (onDigests o) ((c (.inr ⟨x, hx.1⟩)).toNat + m + t * p.N * unread s.2) := by
  obtain ⟨s, k⟩ := s
  have plain (x : F.Turn C C' L.Post) (hx : Count.Plain x) := turn_spent (N := N) (key := key) (υ := 0) (w := onKeys o) (fun _ => rfl)
    (fun _ _ _ _ => congrArg Bool.toNat (store ..)) (fun _ _ => congrArg Bool.toNat (result ..)) hx s
  have stays {x : F.Turn C C' L.Post} {a} (e : (L.turn N key 0 x (s, k)).Spent (onKeys o) a) (l : Leaves (fun r => r.2.2 = k) (L.turn N key 0 x (s, k)))
      {g : _ → G.Code γ} (hg : ∀ r, (g r).Spent (onDigests o) (m + t * p.N * unread r.2.2)) :
      ((L.turn N key 0 x (s, k)).via G.route >>= g).Spent (onDigests o) (a + m + t * p.N * unread k) :=
    stock_stays (Φ := fun r => t * p.N * unread r.2.2) (Spend.via (route_spent o) e) (Local.leaves_via (Keying.leaves_mono l fun _ d => by rw [d]) _) hg
  have flat (x : F.Turn C C' L.Post) (hx : Count.Plain x) {a} (le : handed (onKeys o) x ≤ a) {g : _ → G.Code γ}
      (hg : ∀ r : _ × St L, (g r).Spent (onDigests o) (m + t * p.N * unread r.2.2)) :
      (((fun r => (r.1, r.2, k)) <$> Frame.turn N L.ports key 0 x s).via G.route >>= g).Spent (onDigests o) (a + m + t * p.N * unread k) := by
    rw [via_map]; exact mapped o (Spend.via (route_spent o) (Spend.mono (plain x hx) le)) _ k (fun _ => rfl) hg
  cases x with
  | fix | read => exact hx.1.elim
  | draw j =>
    show (Prog.via _ (_ >>= _) >>= f).Spent _ _
    rw [via_bind]
    refine stock_falls (Φ := fun r => t * p.N * unread r.2.2) (J := fun _ => True)
      (Spend.via (route_spent o) (Spend.mono (plain (.draw j) trivial) (Bool.toNat_le_toNat (draw j)))) (Local.leaves_true _) (fun g _ => ?_) hf
    dsimp only
    split_ifs with d
    · refine ⟨t * p.N, (falls d.2 (fun _ => none) _).1, Spend.via (route_spent o) (Spend.last (Spend.mono (Spend.each fun _ => spent_top _ (reads ..))
        (Nat.mul_comm ..).le) fun _ => trivial), Local.leaves_via (Local.leaves_seq _ fun r => (falls d.2 r _).2) _⟩
    · exact ⟨0, Nat.zero_le _, trivial, le_rfl⟩
  | commit j a =>
    refine Spend.mono (stays (a := 0) ?_ ?_ hf) (by dsimp only; omega)
    · exact Spend.ite (Spend.zero (Spend.sample _ _) fun _ => Spend.zero (spent_ask _ le_rfl) fun _ => Spend.zero (spent_ask _ le_rfl) fun _ =>
        Spend.zero (free_parts (fun z => spent_ask z le_rfl) ..) fun _ => Spend.zero (free_send o ..) fun _ => trivial) trivial
    · exact Local.leaves_ite (Local.leaves_seq _ fun _ => Local.leaves_seq _ fun _ => Local.leaves_seq _ fun _ => Local.leaves_seq _ fun _ => Local.leaves_seq _ fun _ => rfl) rfl
  | late x =>
    refine Spend.mono (stock_stays (c := 0) (Φ := fun r => t * p.N * unread r.2.2) (φ := t * p.N * unread k) ?_ ?_ hf) (by dsimp only; omega)
    · refine Spend.ite (Spend.zero (free_shifted o _) fun r => ?_) trivial
      dsimp only
      split
      exacts [Spend.zero (free_shifted o _) fun _ => Spend.map (Spend.via (route_spent o) (free_send o ..)), trivial]
    · refine Local.leaves_ite (Local.leaves_seq _ fun r => ?_) le_rfl
      dsimp only
      split
      exacts [Local.leaves_seq _ fun _ => Local.leaves_map _ fun _ => le_rfl, le_rfl]
  | start j x => exact flat (.start j x) trivial (Bool.toNat_le_toNat (start j x)) hf
  | engine z =>
    cases z
    · exact flat (.engine (.inl _)) trivial (Bool.toNat_le_toNat (pass _ hx.1)) hf
    · exact flat (.engine (.inr _)) trivial (Nat.zero_le _) hf
  | hash z => exact flat (.hash z) trivial (Nat.zero_le _) hf
  | key a b d => exact flat (.key a b d) trivial (Nat.zero_le _) hf
  | collect j n ρ => exact flat (.collect j n ρ) trivial (Nat.zero_le _) hf
  | «show» j n i y => exact flat (.show j n i y) trivial (Nat.zero_le _) hf
theorem play_calls {P : KeyShown → G.Player (Bytes × Sig)} {n : ℕ} (h : ∀ w, (G.plain (P w)).Calls c n) : (G.play N P).Calls o (n + t * p.N ^ 2) := by
  refine Spend.calls (Spend.aside _ (Spend.aside _ (Spend.aside _ (Spend.aside _ (Spend.of_le (w := onDigests o) ?_
    (Spend.zero (Spend.sample _ _) fun key => Spend.zero (Spend.sample _ _) fun w => ?_))))))
  · rintro ((((c | z) | z) | z) | z) <;> exact le_rfl
  refine Spend.last (Spend.mono (spent_stock (fun s : St L => t * p.N * unread s.2) ?_ (.of_calls (of_plain (h w))) _) ?_) fun r =>
    Spend.last (free_accepts (fun _ => rfl) ..) fun _ => trivial
  · rintro (z | x | ⟨y | u, ds⟩ | ⟨j, l, i, d⟩) s m γ f hf
    · exact mapped o (Spend.mono (free_hashed (fun _ => rfl) z) (Nat.zero_le _)) (·, s) s.2 (fun _ => rfl) hf
    · exact turn_stock N t store result draw start pass reads key x.1 x.2 s m f hf
    · exact mapped o (free_ask o (.inl y, ds) _) (·, s) s.2 (fun _ => rfl) hf
    · cases u
      case shift κ i =>
        exact mapped o (x := if s.1.desk.book.key = none then pure 0 else G.ask (.inr (.shift κ i), ds)) (Spend.ite trivial (free_ask o _ _)) (·, s) s.2 (fun _ => rfl) hf
      all_goals exact mapped o (free_ask o (.inr _, ds) _) (·, s) s.2 (fun _ => rfl) hf
    · refine mapped o (x := G.shows N j l i d s.1) (Spend.mono (a := 0) ?_ (Nat.zero_le _)) (fun r => (r.1, r.2, s.2)) s.2 (fun _ => rfl) hf
      rw [Digests.shows]
      cases s.1.desk.sentAt j l i
      exacts [trivial, Spend.zero (free_digests (fun t ds => free_ask (G := G) o (.inl t, ds) 0) _) fun _ => Spend.ite trivial trivial]
  · rw [unread_first, pow_two, mul_assoc]
omit reads in
theorem play_steps {P : KeyShown → G.Player (Bytes × Sig)} {n : ℕ} (h : ∀ w, (G.plain (P w)).Calls c n) : (G.play N P).Calls o (n + p.N ^ 2) := by
  simpa using play_calls N 1 store result draw start pass (fun _ _ _ => Bool.toNat_le _) h
omit reads in
theorem play_plain (reads : ∀ j a x, o (.inl (.inr (.stream j a x))) = false) {P : KeyShown → G.Player (Bytes × Sig)} {n : ℕ}
    (h : ∀ w, (G.plain (P w)).Calls c n) : (G.play N P).Calls o n := by
  simpa using play_calls N 0 store result draw start pass (fun _ _ _ => by rw [reads]; rfl) h
omit store result draw start pass reads

theorem tallies : Tallies := by
  intro p F C C' V L G N P c q r h
  refine ⟨⟨⟨play_plain (c := fun _ => false) N ?_ ?_ ?_ ?_ ?_ ?_ fun w => Prog.Calls.none _ 0, play_steps N ?_ ?_ ?_ ?_ ?_ fun w => (h w).1.steps,
    play_steps N ?_ ?_ ?_ ?_ ?_ fun w => (h w).1.steps, play_steps N ?_ ?_ ?_ ?_ ?_ fun w => (h w).1.steps,
    Step.few_of_calls (o := fun | .inl (.inr (.run (.start ..))) => true | _ => false) ?_ (play_steps N ?_ ?_ ?_ ?_ ?_ fun w => (h w).1.steps)⟩,
    play_plain N ?_ ?_ ?_ ?_ ?_ ?_ fun w => (h w).1.raw, play_steps N ?_ ?_ ?_ ?_ ?_ fun w => (h w).1.steps⟩,
    play_plain N ?_ ?_ ?_ ?_ ?_ ?_ fun w => (h w).1.fn, fun o => play_plain N ?_ ?_ ?_ ?_ ?_ ?_ fun w => (h w).1.setup o⟩
  all_goals first
    | exact fun _ _ _ _ => rfl | exact fun _ _ => rfl | exact fun _ _ _ => rfl | exact fun _ _ _ => le_rfl | (intro _ e; cases e; done) | (intro _ _ e; cases e; done)
    | (rintro ((_ | _) | _ | _ | _ | _ | _ | _ | _) _ e <;> first | exact e | rfl)
    | (rintro ((_ | c | _ | _ | _ | _) | _) a e <;> first | rfl | (cases c <;> first | rfl | cases e))

end MoulinTables.Two.Run.Hashing
