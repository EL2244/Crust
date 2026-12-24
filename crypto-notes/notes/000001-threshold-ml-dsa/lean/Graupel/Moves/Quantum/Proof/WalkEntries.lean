import Graupel.Moves.Quantum.Proof.WalkEntriesReads
/-! # The two worlds with entries agree until an event that reads no secret of a capsule -/
noncomputable section
namespace Graupel.Reshare.Moves.Steady.Walk
namespace Entry
open Classical Finset Common Adaptive.Tables
open Function hiding eval
open Adaptive.Tables.Box (Distinct pickOne)
open Graupel.Reshare.Moves.Rare (more marks aim coinAt keyAt)
variable {E : Evaluator} {L : Line} {kem : Kem} {α β : Type} {n : L.Place → ℕ} {σ : Seeded kem} {u : (box L σ n).State}
  {H H' : Tab (Val kem n)} {z : (box L σ n).Coins} {t : Shell kem n} {l l' : List (Mark L kem.CT)} (F : Prims E L kem.CT)

variable (z) in
/-- Both calls end alike, and the tie holds if the new ledger, which led gives, is calm. -/
def Done (led : α → Shell kem n → List (Mark L kem.CT)) (r r' : (α × Shell kem n) × (box L σ n).State × Tab (Val kem n)) : Prop :=
  r.1 = (r'.1.1, bare r'.1.2) ∧ r.2.1 = r'.2.1 ∧ (Calm true (led r'.1.1 r'.1.2) → Inv r'.2.1 r.2.2 r'.2.2 z r'.1.2 (led r'.1.1 r'.1.2))
theorem Both.done {p p' : Boxed σ n α} (w : Both u z t l p p') (a : Inv u H H' z t l) {f f' : α → β × Shell kem n} {led}
    (e : ∀ c, f c = ((f' c).1, bare (f' c).2)) (i : ∀ c H H', Inv u H H' z t l → Calm true (led (f' c).1 (f' c).2) →
      Inv u H H' z (f' c).2 (led (f' c).1 (f' c).2)) :
    Coupled (Done z led) 1 0 (lawWith (world n σ) (f <$> p) (u, H)) (lawWith (world n σ) (f' <$> p') (u, H')) := by
  rw [lawWith_map, lawWith_map]
  refine .map ((w H H' a.2).mono ?_ le_rfl le_rfl)
  rintro r r' ⟨q, j, j', w⟩
  exact ⟨by rw [q]; exact e _, j.trans j'.symm, j'.symm ▸ i _ _ _ ⟨a.1, w⟩⟩
theorem sub_ledger (v v' : Vault L kem) (x y) : l ⊆ ledger F l v v' x y := List.subset_append_right ..
theorem after_fallen (v w : Vault L kem) (s g x) : (v.after w s g x).fallen = w.fallen := by
  cases x <;> first | rfl | (simp only [Vault.after]; split <;> rfl)

/-! ## A capsule is sent -/
/-- A slot is taken whose capsule was neither made nor opened before. -/
theorem Inv.use (a : Inv u H H' z t l) (i : l ⊆ l') {v : Vault L kem} (f : v.fallen = t.v.fallen) {e : Slot L n} (o : e.1 ∉ t.v.fallen) {s x k rest}
    (c : Calm true l') (m : .event (.wrapped ((shown σ z).2 e) k s e.1 true) :: rest <:+ l') (j : l ⊆ rest) :
    Inv u H H' z { t with v := v, used := (e, s, x) :: t.used } l' := by
  have no := fun k' a' b' w => (c.suffix m).head ⟨fun q => q.2, .inr (.inl (.inr (.inl ⟨_, _, _, _, k', a', b', rfl, w⟩)))⟩
  have un : ¬ Used t e := fun w => let ⟨_, _, w⟩ := a.1.used e w; no _ _ _ (.inl (j w))
  have us {e'} (w : Used { t with v := v, used := (e, s, x) :: t.used } e') : e' = e ∨ Used t e' :=
    let ⟨y, q, w⟩ := w; (List.mem_cons.1 q).imp (fun q => by rw [← w, q]) (⟨y, ·, w⟩)
  refine ⟨⟨a.1.pub, a.1.key, a.1.coins, a.1.coin, f ▸ a.1.seen, fun e' w q => (us w).elim (fun w => absurd (f ▸ w ▸ q) o) (a.1.fell e' · (f ▸ q)),
    fun e' w => (us w).elim (fun w => ⟨k, s, w ▸ m.subset List.mem_cons_self⟩) fun w => (a.1.used e' w).imp fun _ => .imp fun _ => @i _,
    fun e' x' w => (a.1.noted e' x' w).imp_right fun ⟨y, q, w⟩ => ⟨y, List.mem_cons_of_mem _ q, w⟩⟩,
    a.2.spot, a.2.str, fun e' x' w => (a.2.moved e' x' w).trans ?_, a.2.kept, a.2.fresh, fun e' x' w q => (a.2.early e' x' w q).imp_right fun y =>
      ⟨fun w => (us w).elim (fun w => no 0 s s (.inr (j (w ▸ y.2)))) y.1, i y.2⟩⟩
  have : Shell.sender { t with v := v, used := (e, s, x) :: t.used } e' = t.sender e' := by
    rw [Shell.sender, List.find?_cons_of_neg (by simpa using fun q : e = e' => un (q ▸ (a.1.noted e' x' w).2))]; rfl
  exact congrArg (β := Option Key) (fun b => H' (.inl (sealed ((shown σ z).2 e') b e'.1 x'.input))) this.symm
variable (pub : (box L σ n).Public) (back : Bool) (s : Seat L) (ek : Seat L → kem.EK)
section
variable (r : ℕ) (me : Number) (fresh : Seed) (k : Number) (tid : Digest) (d : Seat L) (t : Shell kem n)
/-- The stores after the coins are read, and the end of the call on the coins c. -/
def mid : Vault L kem := more t.v (marks t.v s (coinAt s me) (keyAt (t.v.ring s) (coinAt s me)) (.capsule me fresh k tid))
def ended (y : kem.CT × Key) (hidden : Bool) : Vault L kem := t.v.after ((mid s me fresh k tid t).note (.wrapped y.1 y.2 s d hidden)) s
  { t.v.ring s with sent := put (t.v.ring s).sent r k (some y) } (.send r me fresh k tid d)
def sent (c : Key) : kem.CT × Shell kem n :=
  if h : d ∉ t.v.fallen ∧ (mid s me fresh k tid t).toward d < if d.2.val < L.n d.1 then n d.1 else 0 then
    let e : Slot L n := ⟨d, _, h.2⟩
    (pub.2 e, { t with v := ended s r me fresh k tid d t (pub.2 e, 0) true, used := (e, s, .capsule me fresh k tid) :: t.used })
  else let y := kem.encaps (if d ∈ t.v.fallen then ek d else t.v.keys d) c
    (y.1, { t with v := ended s r me fresh k tid d t y (d ∉ t.v.fallen) })
theorem shells_send : shells pub back F (.inl (.key s ek (.send r me fresh k tid d))) t = sent pub s ek r me fresh k tid d t <$>
    reading (shelled pub t) t.v (keyAt (t.v.ring s) (coinAt s me)) (.capsule me fresh k tid)
      (aim t.v s (coinAt s me) (keyAt (t.v.ring s) (coinAt s me)) (.capsule me fresh k tid)) := by
  have : store F s.2 (.send r me fresh k tid d) (t.v.ring s) =
      call (R := Need.Ans) (Need.prf (coinAt s me) (keyAt (t.v.ring s) (coinAt s me)) (.capsule me fresh k tid)) >>= fun c =>
        (fun y => (y.1, { t.v.ring s with sent := put (t.v.ring s).sent r k (some y) })) <$> call (R := Need.Ans) (Need.wrap d c) := by
    by_cases o : me.val < 128
    · rw [show coinAt s me = .held s.2 from if_pos o]; simp only [store, if_pos o]; rfl
    · rw [show coinAt s me = .hk from if_neg o]; simp only [store, if_neg o]; rfl
  simp only [shells]
  rw [this, serve_seq, serve_call, needs_prf _ _ _ _ (.inl id), bind_map_left, _root_.map_bind, ← bind_pure_comp]
  refine bind_congr fun c => ?_
  rw [serve_map, serve_call]
  simp only [needs, sent]
  by_cases h : d ∉ t.v.fallen ∧ (mid s me fresh k tid t).toward d < if d.2.val < L.n d.1 then n d.1 else 0
  · rw [dif_pos h]; erw [dif_pos h]; rfl
  · rw [dif_neg h]; erw [dif_neg h]; rfl
end

/-! ## A corruption -/
/-- The slots of the list with an end at s. -/
def Touched (ys : List (Slot L n × Seat L × PrfIn kem.CT)) (e : Slot L n) : Prop := ∃ y ∈ ys, y.1 = e ∧ (y.1.1 = s ∨ y.2.1 = s)
theorem fold_law (ys : List (Slot L n × Seat L × PrfIn kem.CT)) (c : Slot L n → Option Key) (u : (box L σ n).State) (H) :
    lawWith (world n σ) (ys.foldlM (fun (c : Slot L n → Option Key) y => if y.1.1 = s ∨ y.2.1 = s then
      (fun (u : Key) => update c y.1 (some u)) <$> call (Box.Call.sender y.1) else pure c) c : Boxed σ n _) (u, H) =
    .pure (fun e => if Touched s ys e then some (u.coins.2 e) else c e, { u with seen := u.seen ∪ {e | Touched s ys e} }, H) := by
  induction ys generalizing c u with
  | nil => simp [Touched]
  | cons y ys ih =>
    have one (e) : Touched s (y :: ys) e ↔ (y.1 = e ∧ (y.1.1 = s ∨ y.2.1 = s)) ∨ Touched s ys e := by simp [Touched]
    rw [List.foldlM_cons, lawWith_seq]
    split
    · rename_i o
      rw [lawWith_map, lawWith_call, sender_law, PMF.pure_map, PMF.pure_bind, ih]
      refine congrArg _ (Prod.ext (funext fun e => ?_) (congrArg (fun S => ({ u with seen := S }, H)) (Set.ext fun e => ?_)))
      · by_cases q : y.1 = e
        · subst q; simp [one, o]
        · simp [one, q, update_of_ne (Ne.symm q)]
      · simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_ofPred_eq, one, o, and_true, eq_comm (a := e)]; tauto
    · rename_i o
      rw [lawWith_pure, PMF.pure_bind, ih]
      simp only [one, o, and_false, false_or]

/-! ## One call -/
theorem key_done (d : Distinct (shown σ z)) (a : Inv u H H' z t l) {x : KeyCall L kem.CT} {l₀} (i : l ⊆ l₀)
    (o : Reads l₀ s (store F s.2 x (t.v.ring s))) (j : ∀ v y, l₀ ⊆ ledger F l t.v v (.key s ek x) y) :
    Coupled (Done z fun y t' => ledger F l t.v t'.v (.key s ek x) y) 1 0
      (lawWith (world n σ) (shells (shown σ z) false F (.inl (.key s ek x)) (bare t)) (u, H))
      (lawWith (world n σ) (shells (shown σ z) true F (.inl (.key s ek x)) t) (u, H')) := by
  simp only [shells]
  rw [lawWith_map, lawWith_map]
  refine .map ((serve_next s ek d o (a.mono i rfl) _).mono ?_ le_rfl le_rfl)
  rintro r r' ⟨e, e', a'⟩
  exact ⟨by rw [e]; rfl, e', fun _ => a'.mono (j _ _) (after_fallen ..)⟩
theorem door_done (d : Distinct (shown σ z)) (a : Inv u H H' z t l) (x : Door L kem) :
    Coupled (Done z fun y t' => ledger F l t.v t'.v x y) 1 0
      (lawWith (world n σ) (shells (shown σ z) false F (.inl x) (bare t)) (u, H))
      (lawWith (world n σ) (shells (shown σ z) true F (.inl x) t) (u, H')) := by
  rcases x with ⟨s, ek, x⟩ | ⟨k, x⟩ | ⟨s, share⟩ | _ | _
  · by_cases o : Simple x
    · obtain ⟨p, q, e⟩ := store_simple F s.2 o (t.v.ring s)
      exact key_done F s ek d a (List.Subset.refl _) (e _ rfl rfl rfl ▸ reads_of s q _) fun _ _ => sub_ledger F _ _ _ _
    rcases x with _ | _ | ⟨r, me, fresh, k, tid, b⟩ | ⟨r, me, k, tid, got⟩ | _ | _ | _ | _
    case send =>
      rw [shells_send, shells_send]
      refine (both_reading d a.1 t.v _ _ _).done a (fun c => ?_) fun c H H' a => ?_
      · by_cases h : b ∉ t.v.fallen ∧ (mid s me fresh k tid t).toward b < if b.2.val < L.n b.1 then n b.1 else 0
        · rw [sent, sent, dif_pos h]; erw [dif_pos h]; rfl
        · rw [sent, sent, dif_neg h]; erw [dif_neg h]; rfl
      · by_cases h : b ∉ t.v.fallen ∧ (mid s me fresh k tid t).toward b < if b.2.val < L.n b.1 then n b.1 else 0
        · rw [sent, dif_pos h]
          refine fun c => a.use (v := ended ..) (e := ⟨b, _, h.2⟩) (sub_ledger F _ _ _ _) rfl h.1 c
            (by rw [ledger_eq F (g := _ :: marks ..) rfl]; exact List.suffix_refl _) ?_
          exact List.Subset.trans (List.subset_append_right ..) (List.subset_append_right ..)
        · rw [sent, dif_neg h]
          exact fun _ => a.mono (v := ended ..) (sub_ledger F _ _ _ _) rfl
    case link =>
      cases q : (t.v.ring s).sent r k
      · exact key_done F s ek d a (List.Subset.refl _) (by simp only [store, q]; trivial) fun _ _ => sub_ledger F _ _ _ _
      · refine key_done F s ek d a (List.subset_cons_self (.opened s got) _)
          (by simp only [store, q]; exact ⟨trivial, fun _ => ⟨trivial, fun _ => ⟨List.mem_cons_self, fun _ => trivial⟩⟩⟩) fun _ _ => ?_
        exact List.cons_subset.2 ⟨by simp [ledger, noted, q], sub_ledger F _ _ _ _⟩
    all_goals exact absurd trivial o
  · simp only [shells, stores, ask_eq, Functor.map_map]
    exact (both_reading d a.1 t.v k x _).done a (fun _ => rfl) fun _ _ _ a _ => a.mono (sub_ledger F _ _ _ _) rfl
  · simp only [shells]
    rw [lawWith_call_seq, lawWith_call_seq, receiver_law, receiver_law, PMF.pure_bind, PMF.pure_bind, lawWith_seq, lawWith_seq, fold_law, fold_law,
      PMF.pure_bind, PMF.pure_bind]
    have keep {e} (w : t.coins e ≠ none) : (if Touched s t.used e then some (u.coins.2 e) else t.coins e) ≠ none := by split; exacts [nofun, w]
    refine .pure ⟨rfl, rfl, fun _ => ⟨⟨a.1.pub, a.1.key, a.1.coins, fun e c w => ?_, ?_, fun e w f => ?_,
      fun e w => (a.1.used e w).imp fun _ => .imp fun _ => @sub_ledger _ _ _ _ F _ _ _ _ _, a.1.noted⟩, a.2.spot, a.2.str, a.2.moved, a.2.kept,
      a.2.fresh, fun e x m w => (a.2.early e x m w).imp (.inl <| .inl ·) (.imp_right (@sub_ledger _ _ _ _ F _ _ _ _ _))⟩⟩
    · dsimp only at w
      split at w
      · exact ⟨by rw [← Option.some.inj w, a.1.coins], .inr ‹_›⟩
      · exact (a.1.coin e c w).imp_right (.inl <| .inl ·)
    · rintro e ((w | w) | w)
      exacts [(a.1.seen e w).imp keep mem_insert_of_mem, .inr (mem_insert.2 (.inl w)), .inl (by simp [show Touched s t.used e from w])]
    · rcases mem_insert.1 f with f | f
      · obtain ⟨y, i, rfl⟩ := w
        simp [show Touched s t.used y.1 from ⟨y, i, rfl, .inl f⟩]
      · exact keep (a.1.fell e w f)
  all_goals exact .pure ⟨rfl, rfl, fun _ => a.mono (sub_ledger F _ _ _ _) rfl⟩
theorem onBox_eq (g back B) : onBox F σ z g Box.State.entry back B = mean (lawWith (world n σ)
    ((B (shown σ z).1).serve (booked F (shells (shown σ z) back F)) (fresh (.first (shown σ z).1 g))) (start z, fun _ => none))
    fun r => ind (Won F true r.1.1 r.1.2.2) := by
  have := serve_serve_pair (booked F (shells (shown σ z) back F)) (Adaptive.Tables.plain Box.State.entry Spot.Ans) (B (shown σ z).1)
    (fresh (.first (shown σ z).1 g)) (start z)
  refine .trans ?_ (mean_lawWith_serve (ro (law kem n)) _ _ _ _ fun r : ((Bool × St kem n) × _) × _ => ind (Won F true r.1.1.1 r.1.1.2.2))
  rw [this, mean_lawWith_map]; rfl
end Entry
open Classical Common Entry in
/-- **The two worlds with entries.** -/
theorem entries : Entries := fun E L kem F σ B m n u a z g d => by
  rw [onBox_eq, onBox_eq]
  refine sim (grows_booked _) (grows_booked _) (fun _ s s' => s.1 = (Entry.bare s'.1.1, s'.1.2) ∧ s.2.1 = s'.2.1 ∧
    (Calm true s'.1.2 → Inv s'.2.1 s.2.2 s'.2.2 z s'.1.1 s'.1.2)) (fun _ s _ _ r w => by rwa [r.1] at w) ?_ (tame_fine a _)
    (s := (_, _)) (t := (_, _)) ⟨rfl, rfl, fun _ => ⟨⟨rfl, rfl, rfl, nofun, nofun, nofun, nofun, nofun⟩, fun _ _ => rfl, fun _ _ => rfl, nofun,
      fun _ _ _ => rfl, fun _ _ _ _ w => absurd rfl w, fun _ _ _ w => absurd rfl w⟩⟩
  rintro ρ x ⟨_, _, H⟩ ⟨⟨t, l⟩, u, H'⟩ - ⟨e, e', r⟩
  dsimp only at e e' r ⊢
  subst e e'
  by_cases c : Calm true l
  swap
  · exact coupled_all fun y i y' i' => .inr ((decided c).imp (·.mono (leaves_law (grows_booked _ x _) _ y' i'))
      (·.mono (leaves_law (grows_booked _ x _) _ y i)))
  rcases x with x | x <;> simp only [booked] <;> rw [lawWith_map, lawWith_map]
  · refine .map ((door_done F d (r c) x).mono ?_ le_rfl le_rfl)
    rintro y y' ⟨e, e', w⟩
    exact .inl ⟨by rw [e], by rw [e]; rfl, e', w⟩
  · refine .map (((both_reading d (r c).1 t.v x.1 x.2 _).done (r c) (led := fun _ _ => l) (fun _ => by rfl) fun _ _ _ a _ => a).mono ?_ le_rfl le_rfl)
    rintro y y' ⟨e, e', w⟩
    exact .inl ⟨by rw [e], by rw [e], e', w⟩
end Graupel.Reshare.Moves.Steady.Walk
