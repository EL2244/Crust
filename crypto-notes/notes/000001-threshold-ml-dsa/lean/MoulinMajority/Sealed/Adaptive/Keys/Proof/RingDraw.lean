import MoulinMajority.Sealed.Adaptive.Keys.Proof.RingBase
/-! # Draws and secrets are hidden until a fall -/
noncomputable section
namespace MoulinMajority.Adaptive.Sealed.Keys.Ringing
open Common hiding put put_self put_ne
open Classical Function Common.Threshold Common.Hop MoulinMajority.Linking.Guess
open MoulinMajority.Adaptive.Sessions hiding Room
open MoulinMajority.Sessions (Mac Upto serve_bind' via_call' mean_map mean_bind mean_draw mean_ret)
open MoulinMajority.Threshold (serve_map')
open MoulinMajority.Sealed (via_mapM Only.mapM')
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open MoulinMajority.Adaptive.Sealed.Many (runOut Spot Up low lowLaw Ghost Fair)
open MoulinMajority.Adaptive.Sealed.Thin (Single Reach ask_both underDraw pair_comm upto_only only_more)
open scoped ENNReal
set_option exponentiation.threshold 600
variable {G : Setup} {Z α β : Type} {U : Z → Type}
open MoulinMajority.Adaptive.Sealed.Thin (Uses fair_uses Inv Rest₂ fits₂)

/-- A party and a source on which it draws. -/
abbrev Spring (G : Setup) := Party G × Source
variable {X : Type} {Y : X → Type} {fits : Spring G → X → Prop}
/-- A call of the adversary looks at names of fallen parties alone. -/
def Peeks (K : Vault G) : Many.Ask Dig (Spring G) X ⊕ At G → Prop
  | .inl (.eval ..) | .inl (.show _) => False | .inl (.peek k) => k.1 ∈ K.fallen ∨ ∃ z ∈ K.draws, (z.i, z.s) = k | _ => True
structure Careful (c : Kit G (Up Dig (Spring G) Y (Below G))) (fits : Spring G → X → Prop) : Prop where
  (ora : ∀ z, c.ora z = .ask (.inr (.inr z)) .ret) (meet : ∀ K x, Single (Peeks K) _ (c.meet K x)) (more : ∀ K x, Single (Peeks K) _ (c.more K x))
  (eval : ∀ κ u, Only (Uses fits none) (c.eval κ u)) (ring : ∀ κ i, Only (Uses fits none) (c.ring κ i))
  (drawn : ∀ κ i s, Only (Uses fits (some (i, s))) (c.drawn κ i s)) (secret : ∀ κ i s, Only (Uses fits (some (i, s))) (c.secret κ i s))
  (nonce : ∀ κ i s, Only (Uses fits (some (i, s))) (c.nonce κ i s)) (seeds : ∀ κ i s th, Only (Uses fits (some (i, s))) (c.seeds κ i s th))
  (coins : ∀ κ i s t j, Only (Uses fits (some (i, s))) (c.coins κ i s t j))
  shows : ∀ κ i s, c.drawn κ i s = .ask (.inl (.show (i, s))) .ret ∨ c.secret κ i s = .ask (.inl (.show (i, s))) .ret
variable {c : Kit G (Up Dig (Spring G) Y (Below G))} {m : ℕ}
theorem Careful.opened (h : Careful c fits) {L D κ j s} (u : (j, s) ∈ L ∧ ¬ D (j, s)) (l : L.length ≤ m) (g) (f : Thin.Fine L D g) :
    Fair (fun _ _ => True) fits m (c.opened κ j s) g fun z g' => (Thin.Fine L D g' ∧ g.out ⊆ g'.out) ∧ (j, s) ∈ g'.out ∧ (z.i, z.s) = (j, s) := by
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
  have still {β} {o} {p : Prog _ (Up Dig (Spring G) Y (Below G)) β} (w : Only (Uses fits o) p) (u : ∀ k ∈ o, k ∈ K.sources ∧ k.1 ∉ K.fallen) :
      Fair (fun _ _ => True) fits m ((·, K) <$> p) g fun y g => Inv m n y.2 g :=
    (fair_uses w u (by omega) g f).map _ fun _ _ w => ⟨w.1, l', fun k u v => w.2 (a k u v), fun z u => w.2 (b z u)⟩
  have one {β} {p : Prog _ (Up Dig (Spring G) Y (Below G)) β} (w : Single (Peeks K) _ p) :
      Fair (fun _ _ => True) fits m ((·, K) <$> p) g fun y g => Inv m n y.2 g := by
    obtain ⟨z, t, rfl, o⟩ := w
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
  cases q with
  | ora z | side z => exact still (o := none) (h.ora z ▸ ⟨trivial, fun _ => trivial⟩) nofun
  | eval u => exact still (h.eval ..) nofun
  | ask x => exact one (h.meet K x)
  | more x => exact one (h.more K x)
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
  | coins i s t j =>
    rw [Kit.host]; split_ifs with u
    · exact ⟨f, l', a, b⟩
    exact still (h.coins ..) fun k e => by cases e; exact ⟨not_not.1 fun v => u (.inr v), fun v => u (.inl v)⟩
  | fall j =>
    rw [Kit.host]; split_ifs with u
    · exact ⟨f, l', a, b⟩
    have all (L : List (Spring G)) (w : ∀ x ∈ L, x ∈ K.sources ∧ x.1 = j) : ∀ g, Thin.Fine K.sources (·.1 ∈ K.fallen) g →
        Fair (fun _ _ => True) fits m (L.mapM fun x => c.opened K.keys j x.2) g fun d g' => (Thin.Fine K.sources (·.1 ∈ K.fallen) g' ∧ g.out ⊆ g'.out) ∧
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
/-- One level: the cells of both games lie among the cells of the box, through the map e. -/
theorem level [∀ x, Countable (Y x)] (ν : (x : X) → PMF (Y x)) (h : Careful c fits) (c' : Bool → Kit G (Below G))
    (e : At G → Spot Dig (Spring G) X ⊕ At G) (as : (z : At G) → Many.Low Dig (Spring G) Y (Below G) (e z) → Below G z)
    (inj : Injective e) (law : ∀ z, (lowLaw ν (belowLaw G) (e z)).map (as z) = belowLaw G z)
    (same : ∀ late (p : Prims G Bool) κ, (runOut (runOut p c.host { keys := κ }) (low (fun _ _ => True) fits late) []).via call =
      (runOut p (c' late).host { keys := κ }).via fun z => as z <$> call (e z)) : Hides (c' false) (c' true) := fun B v m hv few _ => by
  have q {o} (z) (u : Uses (N := Dig) (Z := At G) fits o z) : Many.isAsk z = false := by
    rcases z with (_ | _ | _ | _) | _ <;> first | rfl | exact u.elim
  have one {K β} {p : Prog _ (Up Dig (Spring G) Y (Below G)) β} (w : Single (Peeks K) _ p) : Single (Many.isOpen · = true) _ p := by
    obtain ⟨z, f, w, o⟩ := w
    exact ⟨z, f, w, by rcases z with (_ | _ | _ | _) | _ <;> first | rfl | exact o.elim⟩
  refine near_of ν (d₀ := []) (fun _ _ _ => trivial) .nil c (unif (Keys G)) (fun κ => { keys := κ }) h.ora (fun K x => one (h.meet K x)) (fun K x => one (h.more K x))
    ⟨fun z => h.ora z ▸ ⟨rfl, fun _ => trivial⟩, fun _ _ => only_more q (h.eval ..), fun _ _ _ => only_more q (h.drawn ..),
      fun _ _ _ => only_more q (h.secret ..), fun _ _ _ => only_more q (h.nonce ..), fun _ _ _ _ => only_more q (h.seeds ..),
      fun _ _ _ _ _ => only_more q (h.coins ..), fun _ _ => only_more q (h.ring ..)⟩ hv
    (fun κ => Fair.runOut h.step _ m _ _ few ⟨⟨.nil, fun _ => id, nofun⟩, by simp, nofun, nofun⟩) c' fun late => congrArg _ (funext fun κ => ?_)
  rw [← via_call' (runOut (runOut ..) ..), same, tools.tables.1 _ _ _ _ _ _ _ e as _ inj law]
/-- The list of shown names, read from the draws of fallen parties. -/
theorem find_drawn (K : Vault G) (f : Drawn G → Dig) (P : Drawn G → Bool) {y : Dig} (h : ∀ z, P z ↔ f z = y) {V : At G → Type} {x : X} :
    low (Y := Y) (V := V) (fun _ _ => True) fits true (.inl (.ask y x)) (K.draws.map fun z => ((z.i, z.s), f z)) = match K.draws.find? P with
      | some z => if fits (z.i, z.s) x then .ask (.inl (.own (z.i, z.s) x)) fun w => .ret (w, K.draws.map fun z => ((z.i, z.s), f z))
        else .ask (.inl (.near (z.i, z.s) y x)) fun w => .ret (w, K.draws.map fun z => ((z.i, z.s), f z))
      | none => .ask (.inl (.base y x)) fun w => .ret (w, K.draws.map fun z => ((z.i, z.s), f z)) := by
  rw [Many.low_late (P := fun p => decide (p.2 = y)) (by simp), List.find?_map,
    show (fun p : Spring G × Dig => decide (p.2 = y)) ∘ (fun z : Drawn G => ((z.i, z.s), f z)) = P from funext fun z => Bool.eq_iff_iff.2 (by simp [h])]
  cases K.draws.find? P <;> rfl

/-! ## Draws -/
def place₂ : At G → Spot Dig (Spring G) (Rest₂ G) ⊕ At G
  | .inl (.inl (.base (.nonce dr i n))) => .inl (.base dr (false, i, n))
  | .inl (.inl (.base (.secret dr i n))) => .inl (.base dr (true, i, n))
  | .inl (.inl (.nonce i s)) => .inl (.own (i, s) (false, i, s.1))
  | .inl (.inl (.secret i s)) => .inl (.own (i, s) (true, i, s.1))
  | .inl (.inl (.drawn i s)) => .inl (.name (i, s))
  | .inl (.inl (.beside j s (.nonce dr i n))) => .inl (.near (j, s) dr (false, i, n))
  | .inl (.inl (.beside j s (.secret dr i n))) => .inl (.near (j, s) dr (true, i, n))
  | z => .inr z
def back₂ : Spot Dig (Spring G) (Rest₂ G) ⊕ At G → At G
  | .inl (.base dr (false, i, n)) => .inl (.inl (.base (.nonce dr i n)))
  | .inl (.base dr (true, i, n)) => .inl (.inl (.base (.secret dr i n)))
  | .inl (.own k (false, _)) => .inl (.inl (.nonce k.1 k.2))
  | .inl (.own k (true, _)) => .inl (.inl (.secret k.1 k.2))
  | .inl (.name k) => .inl (.inl (.drawn k.1 k.2))
  | .inl (.near k dr (false, i, n)) => .inl (.inl (.beside k.1 k.2 (.nonce dr i n)))
  | .inl (.near k dr (true, i, n)) => .inl (.inl (.beside k.1 k.2 (.secret dr i n)))
  | .inr z => z
def as₂ : (z : At G) → Many.Low Dig (Spring G) (fun _ : Rest₂ G => Dig) (Below G) (place₂ z) → Below G z
  | .inl (.inl (.base x)) | .inl (.inl (.beside _ _ x)) => match x with
    | .nonce .. | .secret .. | .hash _ | .keyed .. | .draw .. | .seeds .. | .streams .. | .bindKey .. | .bindSeed .. | .dither .. | .markHash ..
    | .cover .. => fun y => y
  | .inl (.inl (.echo ..)) | .inl (.inl (.mark ..)) | .inl (.inl (.nonce ..)) | .inl (.inl (.cover ..)) | .inl (.inl (.markHash ..)) | .inl (.inl (.key ..))
  | .inl (.inl (.bindKey ..)) | .inl (.inl (.streams ..)) | .inl (.inl (.seeds ..)) | .inl (.inl (.bindSeed ..)) | .inl (.inl (.dither ..))
  | .inl (.inl (.drawn ..)) | .inl (.inl (.secret ..)) | .inr _ => fun y => y
  | .inl (.inr _) => fun y => y
def peek₂ : (c : Cell G) → Prog _ (Up Dig (Spring G) (fun _ : Rest₂ G => Dig) (Below G)) c.Ans := kept (fun | .drawn i s => .ask (.inl (.peek (i, s))) .ret | c => side c) far
def over₂ (G : Setup) : Kit G (Up Dig (Spring G) (fun _ : Rest₂ G => Dig) (Below G)) where
  ora z := .ask (.inr (.inr z)) .ret
  meet K
    | .nonce dr i n => .ask (.inl (.ask dr (false, i, n))) .ret
    | .secret dr i n => .ask (.inl (.ask dr (true, i, n))) .ret
    | x => (Thin.bare K).ask peek₂ (fun x => side (.base x)) x
  more _ x := far (.base x)
  eval _ u := .ask (.inr (.inl (.inr (spareOf u)))) fun y => .ret (spareAs u y)
  drawn _ i s := .ask (.inl (.show (i, s))) .ret
  secret _ i s := .ask (.inl (.eval (i, s) (true, i, s.1))) .ret
  nonce _ i s := .ask (.inl (.eval (i, s) (false, i, s.1))) .ret
  seeds _ i s th := .ask (.inl (.eval (i, s) (true, i, s.1))) fun sv => side (.base (.seeds sv th i))
  coins _ i s t j := .ask (.inl (.eval (i, s) (true, i, s.1))) fun sv => far (.base (.coins sv t i j))
  ring κ i := pure (fun j => κ.1 (pairOf i j), κ.2 i)
theorem careful₂ : Careful (over₂ G) fits₂ := by
  refine ⟨fun _ => rfl, fun K x => ?_, fun _ _ => ⟨_, _, rfl, trivial⟩, fun _ _ => ⟨trivial, fun _ => trivial⟩, fun _ _ => trivial, fun _ _ _ => ⟨rfl, fun _ => trivial⟩,
    fun _ _ _ => ⟨⟨rfl, rfl⟩, fun _ => trivial⟩, fun _ _ _ => ⟨⟨rfl, rfl⟩, fun _ => trivial⟩,
    fun _ _ _ _ => ⟨⟨rfl, rfl⟩, fun _ => ⟨trivial, fun _ => trivial⟩⟩, fun _ _ _ _ _ => ⟨⟨rfl, rfl⟩, fun _ => ⟨trivial, fun _ => trivial⟩⟩, fun _ _ _ => .inl rfl⟩
  have := ask_both (Thin.bare K) (rd := peek₂) (rest := fun x => side (.base x)) (rd' := look) (rest' := base)
    (fun β (p : Prog _ (Up Dig (Spring G) (fun _ : Rest₂ G => Dig) (Below G)) β) _ => Single (Peeks K) β p) x
    (fun c u => by cases u <;> first | exact ⟨_, _, rfl, trivial⟩ | exact ⟨_, _, rfl, .inl ‹_›⟩) ⟨_, _, rfl, trivial⟩
  cases x <;> first | exact this | exact ⟨_, _, rfl, trivial⟩
theorem drawsHidden : Hides (open₁ G) (open₂ G) := by
  refine level (fun _ => unif Dig) careful₂ (fun late => if late then open₂ G else open₁ G) place₂ as₂ (LeftInverse.injective (g := back₂) fun z => ?_) (fun z => ?_)
    fun late p κ => Kit.joint _ _ _ _ _ (fun K => K.draws.map fun z => ((z.i, z.s), z.draw)) id (fun _ => []) (fun z => [((z.i, z.s), z.draw)])
      (fun _ _ => by cases late <;> rfl) (fun K x => ?_) (fun _ _ => by cases late <;> rfl) (fun _ u _ => by cases late <;> cases u <;> rfl)
      (fun _ _ _ _ => by cases late <;> rfl) (fun _ _ _ _ _ => by cases late <;> rfl) (fun _ _ _ _ _ _ => by cases late <;> rfl)
      (fun _ _ s => by rw [List.append_nil]; cases late <;> rfl) (fun _ _ _ _ => by cases late <;> rfl) (fun _ _ => rfl)
      (fun _ _ _ => by simp [List.map_eq_flatMap]) p { keys := κ }
  · rcases z with ((x | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | ⟨_, _, x⟩) | _) | z <;> first | rfl | (cases x <;> rfl)
  · rcases z with ((x | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | ⟨_, _, x⟩) | _) | z <;> first | exact PMF.map_id _ | (cases x <;> exact PMF.map_id _)
  · have other (n : underDraw x = false) := ask_both (Thin.bare K) (rd := peek₂) (rest := fun x => side (.base x)) (rd' := kept look peek) (rest' := base)
      (fun β (p : Prog _ (Up Dig (Spring G) (fun _ : Rest₂ G => Dig) (Below G)) β) p' => (p.serve (low (fun _ _ => True) fits₂ late) (K.draws.map fun z =>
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
abbrev Rest₃ (G : Setup) := (Dig × Party G) ⊕ Task G × Party G × Party G
abbrev Rest₃.Ans (G : Setup) : Rest₃ G → Type := Two (fun _ => Fin 64 → Dig) fun _ => Short
def fits₃ (k : Spring G) : Rest₃ G → Prop | .inl x => x.2 = k.1 | .inr x => x.2.1 = k.1
def place₃ : At G → Spot Dig (Spring G) (Rest₃ G) ⊕ At G
  | .inl (.inl (.base (.seeds sv th i))) => .inl (.base sv (.inl (th, i)))
  | .inl (.inl (.seeds i s th)) => .inl (.own (i, s) (.inl (th, i)))
  | .inl (.inl (.secret i s)) => .inl (.name (i, s))
  | .inl (.inl (.beside j s (.seeds sv th i))) => .inl (.near (j, s) sv (.inl (th, i)))
  | .inl (.inr (.base (.coins sv t i j))) => .inl (.base sv (.inr (t, i, j)))
  | .inl (.inr (.coins i s t j)) => .inl (.own (i, s) (.inr (t, i, j)))
  | .inl (.inr (.beside k s (.coins sv t i j))) => .inl (.near (k, s) sv (.inr (t, i, j)))
  | z => .inr z
def back₃ : Spot Dig (Spring G) (Rest₃ G) ⊕ At G → At G
  | .inl (.base sv (.inl x)) => .inl (.inl (.base (.seeds sv x.1 x.2)))
  | .inl (.own k (.inl x)) => .inl (.inl (.seeds k.1 k.2 x.1))
  | .inl (.name k) => .inl (.inl (.secret k.1 k.2))
  | .inl (.near k sv (.inl x)) => .inl (.inl (.beside k.1 k.2 (.seeds sv x.1 x.2)))
  | .inl (.base sv (.inr x)) => .inl (.inr (.base (.coins sv x.1 x.2.1 x.2.2)))
  | .inl (.own k (.inr x)) => .inl (.inr (.coins k.1 k.2 x.1 x.2.2))
  | .inl (.near k sv (.inr x)) => .inl (.inr (.beside k.1 k.2 (.coins sv x.1 x.2.1 x.2.2)))
  | .inr z => z
def as₃ : (z : At G) → Many.Low Dig (Spring G) (Rest₃.Ans G) (Below G) (place₃ z) → Below G z
  | .inl (.inl (.base x)) | .inl (.inl (.beside _ _ x)) => match x with
    | .nonce .. | .secret .. | .hash _ | .keyed .. | .draw .. | .seeds .. | .streams .. | .bindKey .. | .bindSeed .. | .dither .. | .markHash ..
    | .cover .. => fun y => y
  | .inl (.inl (.echo ..)) | .inl (.inl (.mark ..)) | .inl (.inl (.nonce ..)) | .inl (.inl (.cover ..)) | .inl (.inl (.markHash ..)) | .inl (.inl (.key ..))
  | .inl (.inl (.bindKey ..)) | .inl (.inl (.streams ..)) | .inl (.inl (.seeds ..)) | .inl (.inl (.bindSeed ..)) | .inl (.inl (.dither ..))
  | .inl (.inl (.drawn ..)) | .inl (.inl (.secret ..)) | .inr _ => fun y => y
  | .inl (.inr (.base x)) | .inl (.inr (.beside _ _ x)) => match x with | .cts _ | .half .. | .coins .. | .wide _ => fun y => y
  | .inl (.inr (.echo ..)) | .inl (.inr (.mark ..)) | .inl (.inr (.run ..)) | .inl (.inr (.coins ..)) | .inl (.inr (.table ..)) | .inl (.inr (.flow ..))
  | .inl (.inr (.off ..)) | .inl (.inr (.idle ..)) | .inl (.inr (.wide ..)) | .inl (.inr (.given ..)) => fun y => y
def peek₃ : (c : Cell G) → Prog _ (Up Dig (Spring G) (Rest₃.Ans G) (Below G)) c.Ans := kept (fun | .secret i s => .ask (.inl (.peek (i, s))) .ret | c => side c) far
def over₃ (G : Setup) : Kit G (Up Dig (Spring G) (Rest₃.Ans G) (Below G)) where
  ora z := .ask (.inr (.inr z)) .ret
  meet K
    | .seeds sv th i => .ask (.inl (.ask sv (.inl (th, i)))) .ret
    | x => K.ask peek₃ (fun x => side (.base x)) x
  more _
    | .coins sv t i j => .ask (.inl (.ask sv (.inr (t, i, j)))) .ret
    | x => far (.base x)
  eval _ u := .ask (.inr (.inl (.inr (spareOf u)))) fun y => .ret (spareAs u y)
  drawn _ i s := side (.drawn i s)
  secret _ i s := .ask (.inl (.show (i, s))) .ret
  nonce _ i s := side (.nonce i s)
  seeds _ i s th := .ask (.inl (.eval (i, s) (.inl (th, i)))) .ret
  coins _ i s t j := .ask (.inl (.eval (i, s) (.inr (t, i, j)))) .ret
  ring κ i := pure (fun j => κ.1 (pairOf i j), κ.2 i)
theorem careful₃ : Careful (over₃ G) fits₃ := by
  refine ⟨fun _ => rfl, fun K x => ?_, fun _ x => by cases x <;> exact ⟨_, _, rfl, trivial⟩, fun _ _ => ⟨trivial, fun _ => trivial⟩, fun _ _ => trivial,
    fun _ _ _ => ⟨trivial, fun _ => trivial⟩, fun _ _ _ => ⟨rfl, fun _ => trivial⟩, fun _ _ _ => ⟨trivial, fun _ => trivial⟩,
    fun _ _ _ _ => ⟨⟨rfl, rfl⟩, fun _ => trivial⟩, fun _ _ _ _ _ => ⟨⟨rfl, rfl⟩, fun _ => trivial⟩, fun _ _ _ => .inr rfl⟩
  have := ask_both K (rd := peek₃) (rest := fun x => side (.base x)) (rd' := look) (rest' := base)
    (fun β (p : Prog _ (Up Dig (Spring G) (Rest₃.Ans G) (Below G)) β) _ => Single (Peeks K) β p) x
    (fun c u => by cases u <;> first | exact ⟨_, _, rfl, trivial⟩ | exact ⟨_, _, rfl, .inr ⟨_, ‹_›, rfl⟩⟩) ⟨_, _, rfl, trivial⟩
  cases x <;> first | exact this | exact ⟨_, _, rfl, trivial⟩
theorem secretsHidden : Hides (open₂ G) (open₃ G) := by
  have : ∀ x : Rest₃ G, Countable (Rest₃.Ans G x) := fun x => by cases x <;> infer_instance
  refine level (laws (fun _ => unif (Fin 64 → Dig)) fun _ => unif Short) careful₃ (fun late => if late then open₃ G else open₂ G) place₃ as₃
    (LeftInverse.injective (g := back₃) fun z => ?_)
    (fun z => ?_) fun late p κ => Kit.joint _ _ _ _ _ (fun K => K.draws.map fun z => ((z.i, z.s), z.secret)) id (fun _ => []) (fun z => [((z.i, z.s), z.secret)])
      (fun _ _ => by cases late <;> rfl) (fun K x => ?_) (fun K x => ?_) (fun _ u _ => by cases late <;> cases u <;> rfl) (fun _ _ _ _ => by cases late <;> rfl)
      (fun _ _ _ _ _ => by cases late <;> rfl) (fun _ _ _ _ _ _ => by cases late <;> rfl) (fun _ _ s => by rw [List.append_nil]; cases late <;> rfl)
      (fun _ _ _ _ => by cases late <;> rfl) (fun _ _ => rfl) (fun _ _ _ => by simp [List.map_eq_flatMap]) p { keys := κ }
  · rcases z with ((x | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | ⟨_, _, x⟩) | (x | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | ⟨_, _, x⟩)) | z <;> first | rfl | (cases x <;> rfl)
  · rcases z with ((x | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | ⟨_, _, x⟩) | (x | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | ⟨_, _, x⟩)) | z <;> first | exact PMF.map_id _ | (cases x <;> exact PMF.map_id _)
  · have other (n : ∀ y th i, x ≠ .seeds y th i) := ask_both K (rd := peek₃) (rest := fun x => side (.base x)) (rd' := kept look peek) (rest' := base)
      (fun β (p : Prog _ (Up Dig (Spring G) (Rest₃.Ans G) (Below G)) β) p' => (p.serve (low (fun _ _ => True) fits₃ late)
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
  · cases late
    · cases x <;> rfl
    cases x with
    | coins y t i j =>
      simp only [over₃, Prog.serve]
      rw [find_drawn K (·.secret) (·.secret = y) (by simp)]
      simp only [open₃, if_true, id]
      cases K.draws.find? (·.secret = y) with
      | none => rfl
      | some z =>
        simp only [Option.elim_some]
        split_ifs with u w w
        · cases w; rfl
        · exact (w u).elim
        · exact (u w).elim
        · rfl
    | _ => rfl
end MoulinMajority.Adaptive.Sealed.Keys.Ringing
