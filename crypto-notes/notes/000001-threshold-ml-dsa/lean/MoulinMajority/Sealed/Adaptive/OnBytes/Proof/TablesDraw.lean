import MoulinMajority.Sealed.Adaptive.OnBytes.Proof.TablesBase
/-! # Draws and secrets are hidden until a fall -/
noncomputable section
namespace MoulinMajority.Adaptive.Sealed.OnBytes.Thin
open Classical Function Common Common.Threshold Common.Hop MoulinMajority.Linking.Guess
open MoulinMajority.Adaptive.Sessions
open MoulinMajority.Sessions (Mac via_call')
open MoulinMajority.Sealed.Many (grown)
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open Many (runOut Spot Up low lowLaw Ghost Fair)
open scoped ENNReal
variable {G : Setup} {α β : Type}

/-! ## Callers that keep the rules of the box -/
section
variable {N K X Z : Type} {Y : X → Type} {V : Z → Type} {fits : K → X → Prop} {m : ℕ} {L L' : List K} {D D' : K → Prop} {g : Ghost K}
/-- The call uses no handle but o. -/
def Uses (fits : K → X → Prop) (o : Option K) : Many.Ask N K X ⊕ Z → Prop
  | .inl (.eval k x) => o = some k ∧ fits k x | .inl (.show k) => o = some k | .inl _ => False | .inr _ => True
structure Fine (L : List K) (D : K → Prop) (g : Ghost K) : Prop where (nodup : g.d.Nodup) (sub : g.d ⊆ L) (dead : ∀ k ∈ g.dead, D k)
theorem Fine.mono (h : Fine L D g) (l : L ⊆ L') (d : ∀ k, D k → D' k) : Fine L' D' g := ⟨h.nodup, List.Subset.trans h.sub l, fun k u => d k (h.dead k u)⟩
theorem Fine.room (h : Fine L D g) {k} (u : k ∈ L ∧ ¬ D k) (l : L.length ≤ m) :
    (k ∉ g.dead ∧ (grown g.d k).length ≤ m) ∧ ∀ out, Fine L D ⟨grown g.d k, out, g.dead⟩ := by
  have sub : grown g.d k ⊆ L := fun k' v => (Many.mem_grown.1 v).elim (h.sub ·) (· ▸ u.1)
  exact ⟨⟨fun v => u.2 (h.dead k v), ((Many.grown_nodup h.nodup k).subperm sub).length_le.trans l⟩, fun _ => ⟨Many.grown_nodup h.nodup k, sub, h.dead⟩⟩
theorem fair_uses {o : Option K} {p : Prog _ (Up N K Y V) α} (h : Only (Uses fits o) p) (u : ∀ k ∈ o, k ∈ L ∧ ¬ D k) (l : L.length ≤ m) :
    ∀ g, Fine L D g → Fair (fun _ _ => True) fits m p g fun _ g' => Fine L D g' ∧ g.out ⊆ g'.out := by
  induction p with
  | ret a => exact fun g f => ⟨f, fun _ => id⟩
  | draw q k ih => exact fun g f b _ => ih b (h b) g f
  | ask x k ih =>
    intro g f
    rcases x with (_ | ⟨a, x⟩ | a | _) | z
    · exact h.1.elim
    · obtain ⟨r, f'⟩ := f.room (u a h.1.1) l
      exact ⟨⟨r.1, r.2, trivial, h.1.2⟩, fun y => ih y (h.2 y) _ (f' _)⟩
    · obtain ⟨r, f'⟩ := f.room (u a h.1) l
      exact ⟨r, fun y => (ih y (h.2 y) _ (f' (g.out ++ [a]))).mono fun _ _ w => ⟨w.1, List.Subset.trans (List.subset_append_left ..) w.2⟩⟩
    · exact h.1.elim
    · exact ⟨trivial, fun y => ih y (h.2 y) g f⟩
end
abbrev Handle (G : Setup) := Party G × Source
variable {X : Type} {Y : X → Type} {fits : Handle G → X → Prop}
/-- A call of the adversary looks at names of fallen parties alone. -/
def Peeks (K : Vault G) : Many.Ask Dig (Handle G) X ⊕ At G → Prop
  | .inl (.eval ..) | .inl (.show _) => False | .inl (.peek k) => k.1 ∈ K.fallen ∨ ∃ z ∈ K.draws, (z.i, z.s) = k | _ => True
structure Careful (c : Kit G (Up Dig (Handle G) Y (Below G))) (fits : Handle G → X → Prop) : Prop where
  (ora : ∀ z, c.ora z = .ask (.inr (.inr z)) .ret) (meet : ∀ K x, Single (Peeks K) _ (c.meet K x))
  (eval : ∀ κ u, Only (Uses fits none) (c.eval κ u)) (ring : ∀ κ i, Only (Uses fits none) (c.ring κ i))
  (drawn : ∀ κ i s, Only (Uses fits (some (i, s))) (c.drawn κ i s)) (secret : ∀ κ i s, Only (Uses fits (some (i, s))) (c.secret κ i s))
  (nonce : ∀ κ i s, Only (Uses fits (some (i, s))) (c.nonce κ i s)) (seeds : ∀ κ i s th, Only (Uses fits (some (i, s))) (c.seeds κ i s th))
  shows : ∀ κ i s, c.drawn κ i s = .ask (.inl (.show (i, s))) .ret ∨ c.secret κ i s = .ask (.inl (.show (i, s))) .ret
/-- The handles in use are draws that were noted, and those of fallen parties are shown. -/
def Inv (m n : ℕ) (K : Vault G) (g : Ghost (Handle G)) : Prop := Fine K.sources (·.1 ∈ K.fallen) g ∧ K.sources.length + n ≤ m ∧
  (∀ k ∈ K.sources, k.1 ∈ K.fallen → k ∈ g.out) ∧ ∀ z ∈ K.draws, (z.i, z.s) ∈ g.out
variable {c : Kit G (Up Dig (Handle G) Y (Below G))} {m : ℕ}
theorem Careful.opened (h : Careful c fits) {L D κ j s} (u : (j, s) ∈ L ∧ ¬ D (j, s)) (l : L.length ≤ m) (g) (f : Fine L D g) :
    Fair (fun _ _ => True) fits m (c.opened κ j s) g fun z g' => (Fine L D g' ∧ g.out ⊆ g'.out) ∧ (j, s) ∈ g'.out ∧ (z.i, z.s) = (j, s) := by
  have u' : ∀ k ∈ some (j, s), k ∈ L ∧ ¬ D k := fun k e => by cases e; exact u
  rw [Kit.opened]
  rcases h.shows κ j s with e | e
  · obtain ⟨r, f'⟩ := f.room u l
    rw [e]
    exact ⟨r, fun y => (fair_uses (h.secret κ j s) u' l _ (f' (g.out ++ [(j, s)]))).bind fun _ _ w =>
      ⟨⟨w.1, List.Subset.trans (List.subset_append_left ..) w.2⟩, w.2 (by simp), rfl⟩⟩
  · refine (fair_uses (h.drawn κ j s) u' l g f).bind fun _ g' w => ?_
    obtain ⟨r, f'⟩ := w.1.room u l
    rw [e]
    exact ⟨r, fun y => ⟨⟨f' _, List.Subset.trans w.2 (List.subset_append_left ..)⟩, List.mem_append_right _ (.head _), rfl⟩⟩
theorem Careful.step (h : Careful c fits) (q : Prim G) (K g n) (I : Inv m (n + q.draws.toNat) K g) :
    Fair (fun _ _ => True) fits m (c.host q K) g fun y g => Inv m n y.2 g := by
  obtain ⟨f, l, a, b⟩ := I
  have l' : K.sources.length + n ≤ m := by omega
  have still {β} {o} {p : Prog _ (Up Dig (Handle G) Y (Below G)) β} (w : Only (Uses fits o) p) (u : ∀ k ∈ o, k ∈ K.sources ∧ k.1 ∉ K.fallen) :
      Fair (fun _ _ => True) fits m ((·, K) <$> p) g fun y g => Inv m n y.2 g :=
    (fair_uses w u (by omega) g f).map _ fun _ _ w => ⟨w.1, l', fun k u v => w.2 (a k u v), fun z u => w.2 (b z u)⟩
  cases q with
  | ora z | side z => exact still (o := none) (h.ora z ▸ ⟨trivial, fun _ => trivial⟩) nofun
  | eval u => exact still (h.eval ..) nofun
  | ask x =>
    obtain ⟨z, t, e, o⟩ := h.meet K x
    rw [Kit.host, e]
    rcases z with (_ | _ | _ | k) | z
    · exact ⟨trivial, fun _ => ⟨f, l', a, b⟩⟩
    · exact o.elim
    · exact o.elim
    · by_cases u : k ∈ g.out
      · exact ⟨.inl u, fun _ => by rw [Ghost.next, if_pos u]; exact ⟨f, l', a, b⟩⟩
      have w : k.1 ∈ K.fallen := o.resolve_right fun ⟨z, v, e⟩ => u (e ▸ b z v)
      exact ⟨.inr fun v => u (a k (f.sub v) w), fun _ => by
        rw [Ghost.next, if_neg u]; exact ⟨⟨f.nodup, f.sub, List.forall_mem_cons.2 ⟨w, f.dead⟩⟩, l', a, b⟩⟩
    · exact ⟨trivial, fun _ => ⟨f, l', a, b⟩⟩
  | nonce i s =>
    rw [Kit.host]; split_ifs with u
    · exact ⟨f, l', a, b⟩
    have l₁ : ((i, s) :: K.sources).length + n ≤ m := by simp [Prim.draws] at l ⊢; omega
    exact (fair_uses (L := (i, s) :: K.sources) (h.nonce ..) (fun k e => by cases e; exact ⟨.head _, u⟩) (by omega) g
      (f.mono (List.subset_cons_self ..) fun _ => id)).map _ fun _ _ w =>
        ⟨w.1, l₁, fun k v d => w.2 (a k ((List.mem_cons.1 v).resolve_left fun e => u (by subst e; exact d)) d), fun z u => w.2 (b z u)⟩
  | seeds i s th =>
    rw [Kit.host]; split_ifs with u
    · exact ⟨f, l', a, b⟩
    exact still (h.seeds ..) fun k e => by cases e; exact ⟨not_not.1 fun v => u (.inr v), fun v => u (.inl v)⟩
  | fall j =>
    rw [Kit.host]; split_ifs with u
    · exact ⟨f, l', a, b⟩
    have all (L : List (Handle G)) (w : ∀ x ∈ L, x ∈ K.sources ∧ x.1 = j) : ∀ g, Fine K.sources (·.1 ∈ K.fallen) g →
        Fair (fun _ _ => True) fits m (L.mapM fun x => c.opened K.keys j x.2) g fun d g' => (Fine K.sources (·.1 ∈ K.fallen) g' ∧ g.out ⊆ g'.out) ∧
          (∀ x ∈ L, x ∈ g'.out) ∧ ∀ z ∈ d, (z.i, z.s) ∈ g'.out := by
      induction L with
      | nil => exact fun g f => ⟨⟨f, fun _ => id⟩, nofun, nofun⟩
      | cons x L ih =>
        intro g f
        obtain ⟨⟨i, s⟩, rfl⟩ : ∃ y, y = x := ⟨x, rfl⟩
        obtain ⟨v, rfl⟩ := w _ (.head _)
        rw [List.mapM_cons]
        refine (h.opened ⟨v, u⟩ (by omega) g f).bind fun z g₁ t => (ih (fun x v => w x (.tail _ v)) g₁ t.1.1).bind fun d g₂ t' => ?_
        exact ⟨⟨t'.1.1, List.Subset.trans t.1.2 t'.1.2⟩, List.forall_mem_cons.2 ⟨t'.1.2 t.2.1, t'.2.1⟩, List.forall_mem_cons.2 ⟨t.2.2 ▸ t'.1.2 t.2.1, t'.2.2⟩⟩
    refine (fair_uses (h.ring ..) nofun (by omega) g f).bind fun k g₁ t => (all _ (fun x v => by simpa using v) g₁ t.1).bind fun d g₂ t' => ?_
    have out := List.Subset.trans t.2 t'.1.2
    refine ⟨t'.1.1.mono (fun _ => id) fun _ => List.mem_append_left _, l', fun k v e => (List.mem_append.1 e).elim (fun e => out (a k v e)) fun e => ?_,
      fun z v => (List.mem_append.1 v).elim (fun v => out (b z v)) (t'.2.2 z)⟩
    exact t'.2.1 k (by simpa [v] using e)
theorem only_more {Z : Type} {W : Z → Type} {P P' : Z → Prop} (u : ∀ z, P z → P' z) {p : Prog Z W α} (h : Only P p) : Only P' p := by
  induction p with
  | ret a => trivial
  | draw q k ih => exact fun b => ih b (h b)
  | ask x k ih => exact ⟨u _ h.1, fun y => ih y (h.2 y)⟩
/-- One level: the cells of both games lie among the cells of the box, through the map e. -/
theorem level [∀ x, Countable (Y x)] (ν : (x : X) → PMF (Y x)) (h : Careful c fits) (c' : Bool → Kit G (Below G))
    (e : At G → Spot Dig (Handle G) X ⊕ At G) (as : (z : At G) → Many.Low Dig (Handle G) Y (Below G) (e z) → Below G z)
    (inj : Injective e) (law : ∀ z, (lowLaw ν (belowLaw G) (e z)).map (as z) = belowLaw G z)
    (same : ∀ late (p : Prims G Bool) κ, (runOut (runOut p c.host { keys := κ }) (low (fun _ _ => True) fits late) []).via call =
      (runOut p (c' late).host { keys := κ }).via fun z => as z <$> call (e z)) : Hides (c' false) (c' true) := fun B v m hv few _ => by
  have q {o} (z) (u : Uses (N := Dig) (Z := At G) fits o z) : Many.isAsk z = false := by
    rcases z with (_ | _ | _ | _) | _ <;> first | rfl | exact u.elim
  refine near_of ν (d₀ := []) (fun _ _ _ => trivial) .nil c (unif (Keys G)) (fun κ => { keys := κ }) h.ora (fun K x => ?_)
    ⟨fun z => h.ora z ▸ ⟨rfl, fun _ => trivial⟩, fun _ _ => only_more q (h.eval ..), fun _ _ _ => only_more q (h.drawn ..),
      fun _ _ _ => only_more q (h.secret ..), fun _ _ _ => only_more q (h.nonce ..), fun _ _ _ _ => only_more q (h.seeds ..), fun _ _ => only_more q (h.ring ..)⟩ hv
    (fun κ => Fair.runOut h.step _ m _ _ few ⟨⟨.nil, fun _ => id, nofun⟩, by simp, nofun, nofun⟩) c' fun late => congrArg _ (funext fun κ => ?_)
  · obtain ⟨z, f, w, o⟩ := h.meet K x
    exact ⟨z, f, w, by rcases z with (_ | _ | _ | _) | _ <;> first | rfl | exact o.elim⟩
  · rw [← via_call' (runOut (runOut ..) ..), same, tools.tables.1 _ _ _ _ _ _ _ e as _ inj law]
/-- The list of shown names, read from the draws of fallen parties. -/
theorem find_drawn (K : Vault G) (f : Drawn G → Dig) (P : Drawn G → Bool) {y : Dig} (h : ∀ z, P z ↔ f z = y) {V : At G → Type} {x : X} :
    low (Y := Y) (V := V) (fun _ _ => True) fits true (.inl (.ask y x)) (K.draws.map fun z => ((z.i, z.s), f z)) = match K.draws.find? P with
      | some z => if fits (z.i, z.s) x then .ask (.inl (.own (z.i, z.s) x)) fun w => .ret (w, K.draws.map fun z => ((z.i, z.s), f z))
        else .ask (.inl (.near (z.i, z.s) y x)) fun w => .ret (w, K.draws.map fun z => ((z.i, z.s), f z))
      | none => .ask (.inl (.base y x)) fun w => .ret (w, K.draws.map fun z => ((z.i, z.s), f z)) := by
  rw [Many.low_late (P := fun p => decide (p.2 = y)) (by simp), List.find?_map,
    show (fun p : Handle G × Dig => decide (p.2 = y)) ∘ (fun z : Drawn G => ((z.i, z.s), f z)) = P from funext fun z => Bool.eq_iff_iff.2 (by simp [h])]
  cases K.draws.find? P <;> rfl

/-! ## Draws -/
abbrev Rest₂ (G : Setup) := Bool × Party G × ℕ
def fits₂ (k : Handle G) (x : Rest₂ G) : Prop := x.2 = (k.1, k.2.1 % 2 ^ 64)
def place₂ : At G → Spot Dig (Handle G) (Rest₂ G) ⊕ At G
  | .inl (.base (.nonce dr i n)) => .inl (.base dr (false, i, n))
  | .inl (.base (.secret dr i n)) => .inl (.base dr (true, i, n))
  | .inl (.nonce i s) => .inl (.own (i, s) (false, i, s.1 % 2 ^ 64))
  | .inl (.secret i s) => .inl (.own (i, s) (true, i, s.1 % 2 ^ 64))
  | .inl (.drawn i s) => .inl (.name (i, s))
  | .inl (.beside j s (.nonce dr i n)) => .inl (.near (j, s) dr (false, i, n))
  | .inl (.beside j s (.secret dr i n)) => .inl (.near (j, s) dr (true, i, n))
  | z => .inr z
def back₂ : Spot Dig (Handle G) (Rest₂ G) ⊕ At G → At G
  | .inl (.base dr (false, i, n)) => .inl (.base (.nonce dr i n))
  | .inl (.base dr (true, i, n)) => .inl (.base (.secret dr i n))
  | .inl (.own k (false, _)) => .inl (.nonce k.1 k.2)
  | .inl (.own k (true, _)) => .inl (.secret k.1 k.2)
  | .inl (.name k) => .inl (.drawn k.1 k.2)
  | .inl (.near k dr (false, i, n)) => .inl (.beside k.1 k.2 (.nonce dr i n))
  | .inl (.near k dr (true, i, n)) => .inl (.beside k.1 k.2 (.secret dr i n))
  | .inr z => z
def as₂ : (z : At G) → Many.Low Dig (Handle G) (fun _ : Rest₂ G => Dig) (Below G) (place₂ z) → Below G z
  | .inl (.base x) | .inl (.beside _ _ x) => match x with
    | .nonce .. | .secret .. | .hash _ | .keyed .. | .draw .. | .seeds .. | .streams .. | .bindKey .. | .bindSeed .. | .dither .. | .markHash ..
    | .cover .. | .audit .. => fun y => y
  | .inl (.echo ..) | .inl (.mark ..) | .inl (.nonce ..) | .inl (.cover ..) | .inl (.markHash ..) | .inl (.key ..) | .inl (.bindKey ..) | .inl (.streams ..)
  | .inl (.seeds ..) | .inl (.bindSeed ..) | .inl (.dither ..) | .inl (.drawn ..) | .inl (.secret ..) | .inr _ => fun y => y
def over₂ (G : Setup) : Kit G (Up Dig (Handle G) (fun _ : Rest₂ G => Dig) (Below G)) where
  ora z := .ask (.inr (.inr z)) .ret
  meet K
    | .nonce dr i n => .ask (.inl (.ask dr (false, i, n))) .ret
    | .secret dr i n => .ask (.inl (.ask dr (true, i, n))) .ret
    | x => (bare K).ask (fun | .drawn i s => .ask (.inl (.peek (i, s))) .ret | c => side c) (fun x => side (.base x)) x
  eval _ u := .ask (.inr (.inl (cellOf u))) fun y => .ret (cellAs u y)
  drawn _ i s := .ask (.inl (.show (i, s))) .ret
  secret _ i s := .ask (.inl (.eval (i, s) (true, i, s.1 % 2 ^ 64))) .ret
  nonce _ i s := .ask (.inl (.eval (i, s) (false, i, s.1 % 2 ^ 64))) .ret
  seeds _ i s th := .ask (.inl (.eval (i, s) (true, i, s.1 % 2 ^ 64))) fun sv => side (.base (.seeds sv th i))
  ring κ i := pure (fun j => κ.1 (pairOf i j), κ.2 i)
theorem careful₂ : Careful (over₂ G) fits₂ := by
  refine ⟨fun _ => rfl, fun K x => ?_, fun _ _ => ⟨trivial, fun _ => trivial⟩, fun _ _ => trivial, fun _ _ _ => ⟨rfl, fun _ => trivial⟩,
    fun _ _ _ => ⟨⟨rfl, rfl⟩, fun _ => trivial⟩, fun _ _ _ => ⟨⟨rfl, rfl⟩, fun _ => trivial⟩,
    fun _ _ _ _ => ⟨⟨rfl, rfl⟩, fun _ => ⟨trivial, fun _ => trivial⟩⟩, fun _ _ _ => .inl rfl⟩
  have := ask_both (bare K) (rd := fun | .drawn i s => .ask (.inl (.peek (i, s))) .ret | c => side c) (rest := fun x => side (.base x)) (rd' := look) (rest' := base)
    (fun β (p : Prog _ (Up Dig (Handle G) (fun _ : Rest₂ G => Dig) (Below G)) β) _ => Single (Peeks K) β p) x
    (fun c u => by cases u <;> first | exact ⟨_, _, rfl, trivial⟩ | exact ⟨_, _, rfl, .inl ‹_›⟩) ⟨_, _, rfl, trivial⟩
  cases x <;> first | exact this | exact ⟨_, _, rfl, trivial⟩
theorem drawsHidden : Hides (open₁ G) (open₂ G) := by
  refine level (fun _ => unif Dig) careful₂ (fun late => if late then open₂ G else open₁ G) place₂ as₂ (LeftInverse.injective (g := back₂) fun z => ?_) (fun z => ?_)
    fun late p κ => Kit.joint _ _ _ _ _ (fun K => K.draws.map fun z => ((z.i, z.s), z.draw)) id (fun _ => []) (fun z => [((z.i, z.s), z.draw)])
      (fun _ _ => by cases late <;> rfl) (fun K x => ?_) (fun _ u _ => by cases late <;> cases u <;> rfl) (fun _ _ _ _ => by cases late <;> rfl)
      (fun _ _ _ _ _ => by cases late <;> rfl) (fun _ _ s => by rw [List.append_nil]; cases late <;> rfl) (fun _ _ _ _ => by cases late <;> rfl) (fun _ _ => rfl)
      (fun _ _ _ => by simp [List.map_eq_flatMap]) p { keys := κ }
  · rcases z with (x | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | ⟨_, _, x⟩) | z <;> first | rfl | (cases x <;> rfl)
  · rcases z with (x | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | ⟨_, _, x⟩) | z <;> first | exact PMF.map_id _ | (cases x <;> exact PMF.map_id _)
  · have other (n : underDraw x = false) := ask_both (bare K) (rd := fun | .drawn i s => .ask (.inl (.peek (i, s))) .ret | c => side c)
      (rest := fun x => side (.base x)) (rd' := look) (rest' := base)
      (fun β (p : Prog _ (Up Dig (Handle G) (fun _ : Rest₂ G => Dig) (Below G)) β) p' => (p.serve (low (fun _ _ => True) fits₂ late) (K.draws.map fun z =>
        ((z.i, z.s), z.draw))).via call = (·, K.draws.map fun z => ((z.i, z.s), z.draw)) <$> p'.via fun z => as₂ z <$> call (place₂ z)) x
      (fun c u => by cases u <;> first | rfl | contradiction) (by cases x <;> first | rfl | cases n)
    cases late
    · cases x <;> first | exact other rfl | rfl
    cases x with
    | nonce y i n | secret y i n =>
      simp only [over₂, Prog.serve]
      rw [find_drawn K (·.draw) (·.draw = y) (by simp)]
      simp only [open₂, underDraw, if_true, Vault.ask, id]
      cases K.draws.find? (·.draw = y) with
      | none => rfl
      | some z =>
        simp only [Option.elim_some]
        split_ifs with u w w
        · cases w; rfl
        · exact (w u).elim
        · exact (u w).elim
        · rfl
    | _ => exact other rfl

/-! ## Secrets -/
def fits₃ (k : Handle G) (x : Dig × Party G) : Prop := x.2 = k.1
def place₃ : At G → Spot Dig (Handle G) (Dig × Party G) ⊕ At G
  | .inl (.base (.seeds sv th i)) => .inl (.base sv (th, i))
  | .inl (.seeds i s th) => .inl (.own (i, s) (th, i))
  | .inl (.secret i s) => .inl (.name (i, s))
  | .inl (.beside j s (.seeds sv th i)) => .inl (.near (j, s) sv (th, i))
  | z => .inr z
def back₃ : Spot Dig (Handle G) (Dig × Party G) ⊕ At G → At G
  | .inl (.base sv x) => .inl (.base (.seeds sv x.1 x.2))
  | .inl (.own k x) => .inl (.seeds k.1 k.2 x.1)
  | .inl (.name k) => .inl (.secret k.1 k.2)
  | .inl (.near k sv x) => .inl (.beside k.1 k.2 (.seeds sv x.1 x.2))
  | .inr z => z
def as₃ : (z : At G) → Many.Low Dig (Handle G) (fun _ : Dig × Party G => Fin 64 → Dig) (Below G) (place₃ z) → Below G z
  | .inl (.base x) | .inl (.beside _ _ x) => match x with
    | .nonce .. | .secret .. | .hash _ | .keyed .. | .draw .. | .seeds .. | .streams .. | .bindKey .. | .bindSeed .. | .dither .. | .markHash ..
    | .cover .. | .audit .. => fun y => y
  | .inl (.echo ..) | .inl (.mark ..) | .inl (.nonce ..) | .inl (.cover ..) | .inl (.markHash ..) | .inl (.key ..) | .inl (.bindKey ..) | .inl (.streams ..)
  | .inl (.seeds ..) | .inl (.bindSeed ..) | .inl (.dither ..) | .inl (.drawn ..) | .inl (.secret ..) | .inr _ => fun y => y
def over₃ (G : Setup) : Kit G (Up Dig (Handle G) (fun _ : Dig × Party G => Fin 64 → Dig) (Below G)) where
  ora z := .ask (.inr (.inr z)) .ret
  meet K
    | .seeds sv th i => .ask (.inl (.ask sv (th, i))) .ret
    | x => K.ask (fun | .secret i s => .ask (.inl (.peek (i, s))) .ret | c => side c) (fun x => side (.base x)) x
  eval _ u := .ask (.inr (.inl (cellOf u))) fun y => .ret (cellAs u y)
  drawn _ i s := side (.drawn i s)
  secret _ i s := .ask (.inl (.show (i, s))) .ret
  nonce _ i s := side (.nonce i s)
  seeds _ i s th := .ask (.inl (.eval (i, s) (th, i))) .ret
  ring κ i := pure (fun j => κ.1 (pairOf i j), κ.2 i)
theorem careful₃ : Careful (over₃ G) fits₃ := by
  refine ⟨fun _ => rfl, fun K x => ?_, fun _ _ => ⟨trivial, fun _ => trivial⟩, fun _ _ => trivial, fun _ _ _ => ⟨trivial, fun _ => trivial⟩,
    fun _ _ _ => ⟨rfl, fun _ => trivial⟩, fun _ _ _ => ⟨trivial, fun _ => trivial⟩, fun _ _ _ _ => ⟨⟨rfl, rfl⟩, fun _ => trivial⟩, fun _ _ _ => .inr rfl⟩
  have := ask_both K (rd := fun | .secret i s => .ask (.inl (.peek (i, s))) .ret | c => side c) (rest := fun x => side (.base x)) (rd' := look) (rest' := base)
    (fun β (p : Prog _ (Up Dig (Handle G) (fun _ : Dig × Party G => Fin 64 → Dig) (Below G)) β) _ => Single (Peeks K) β p) x
    (fun c u => by cases u <;> first | exact ⟨_, _, rfl, trivial⟩ | exact ⟨_, _, rfl, .inr ⟨_, ‹_›, rfl⟩⟩) ⟨_, _, rfl, trivial⟩
  cases x <;> first | exact this | exact ⟨_, _, rfl, trivial⟩
theorem secretsHidden : Hides (open₂ G) (open₃ G) := by
  refine level (fun _ => unif (Fin 64 → Dig)) careful₃ (fun late => if late then open₃ G else open₂ G) place₃ as₃ (LeftInverse.injective (g := back₃) fun z => ?_)
    (fun z => ?_) fun late p κ => Kit.joint _ _ _ _ _ (fun K => K.draws.map fun z => ((z.i, z.s), z.secret)) id (fun _ => []) (fun z => [((z.i, z.s), z.secret)])
      (fun _ _ => by cases late <;> rfl) (fun K x => ?_) (fun _ u _ => by cases late <;> cases u <;> rfl) (fun _ _ _ _ => by cases late <;> rfl)
      (fun _ _ _ _ _ => by cases late <;> rfl) (fun _ _ s => by rw [List.append_nil]; cases late <;> rfl) (fun _ _ _ _ => by cases late <;> rfl) (fun _ _ => rfl)
      (fun _ _ _ => by simp [List.map_eq_flatMap]) p { keys := κ }
  · rcases z with (x | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | ⟨_, _, x⟩) | z <;> first | rfl | (cases x <;> rfl)
  · rcases z with (x | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | ⟨_, _, x⟩) | z <;> first | exact PMF.map_id _ | (cases x <;> exact PMF.map_id _)
  · have other (n : ∀ y th i, x ≠ .seeds y th i) := ask_both K (rd := fun | .secret i s => .ask (.inl (.peek (i, s))) .ret | c => side c)
      (rest := fun x => side (.base x)) (rd' := look) (rest' := base)
      (fun β (p : Prog _ (Up Dig (Handle G) (fun _ : Dig × Party G => Fin 64 → Dig) (Below G)) β) p' => (p.serve (low (fun _ _ => True) fits₃ late)
        (K.draws.map fun z => ((z.i, z.s), z.secret))).via call = (·, K.draws.map fun z => ((z.i, z.s), z.secret)) <$> p'.via fun z => as₃ z <$> call (place₃ z)) x
      (fun c u => by cases u <;> first | exact (n _ _ _ rfl).elim | rfl) (by cases x <;> first | exact (n _ _ _ rfl).elim | rfl)
    cases late
    · cases x <;> first | exact other nofun | rfl
    cases x with
    | seeds y th i =>
      simp only [over₃, Prog.serve]
      rw [find_drawn K (·.secret) (·.secret = y) (by simp)]
      simp only [open₃, if_true, Vault.ask, id]
      cases K.draws.find? (·.secret = y) with
      | none => rfl
      | some z =>
        simp only [Option.elim_some]
        split_ifs with u w w
        · cases w; rfl
        · exact (w u).elim
        · exact (u w).elim
        · rfl
    | _ => exact other nofun
end MoulinMajority.Adaptive.Sealed.OnBytes.Thin
