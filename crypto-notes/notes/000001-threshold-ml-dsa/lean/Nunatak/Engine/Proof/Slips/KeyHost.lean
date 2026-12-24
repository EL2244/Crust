import Nunatak.Engine.Statement.Sim
import Nunatak.Engine.Proof.Slips.KeyTools
/-! # A host that keeps the keys of the seeds

The salts and MAC keys of the seeds enter the engine only as keys of calls of the digest and the MAC. This file moves them
into a host. A program asks it for the seed of a pair at a name and gets the seed with each key replaced by a label of the
pair. It calls the digest or the MAC under the key of a seed by naming the pair and the name, or it calls an oracle at a point
of its own choice, whose key the host notes.

The host `lazy` answers as the engine's oracles do. The host `apart` answers the calls under the keys of hidden seeds from
private tables and never reads these keys. The two agree until a key of a hidden seed meets another or a noted key. So for
any program the chance that this happens under `lazy` is that for keys drawn after the run (`lazy_met`), which the counts of
listed and noted keys at the end of a run bound (`PSt.Small`, `Covers`). -/
noncomputable section
namespace Nunatak.Engine.Slips
open Classical Function Common Nunatak.Protocol
open scoped ENNReal
set_option synthInstance.maxHeartbeats 1000000
set_option synthInstance.maxSize 100000
variable {F : Field₂} {M : EtaMac}

/-- A seed's place: the party that lacks the pair key, and the name of the batch. -/
abbrev Place := Party × Sid
/-- The seed with its salt and its two MAC keys replaced. -/
def setKeys (v : Seed F M) (k : Fin 3 → B32) : Seed F M := { v with salt := k 0, linkMac := k 1, exchangeMac := k 2 }
/-- The salt and the two MAC keys of a seed. -/
def getKeys (v : Seed F M) : Fin 3 → B32 := ![v.salt, v.linkMac, v.exchangeMac]
/-- The label of a party, as a key. -/
def enc (p : Party) : B32 := fun i => if i.val = p.val then 1 else 0
/-- The party of a label. -/
def dec (k : B32) : Party := if k = enc 0 then 0 else if k = enc 1 then 1 else 2
/-- The seed with each key replaced by the label of a party. -/
def lab (p : Party) (v : Seed F M) : Seed F M := setKeys v fun _ => enc p
/-- Which key of a seed a MAC is under: the key of the dealer's link for a part, and the key of the exchange otherwise. -/
def macSlot : MacIn F M → Fin 3 | .one _ => 1 | .two _ => 1 | _ => 2
/-- The key of a call, if it has one. -/
def keyOf : Call F M → List B32 | .digest k _ _ => [k] | .mac k _ => [k] | _ => []

theorem dec_enc (p : Party) : dec (enc p) = p := by
  have h : ∀ p q : Party, p ≠ q → enc p ≠ enc q := fun p q n e => by
    have := congrFun e ⟨p.val, by omega⟩
    simp only [enc, if_true] at this
    rw [if_neg fun e => n (Fin.ext e)] at this
    exact one_ne_zero this
  unfold dec
  fin_cases p
  · simp
  · rw [if_neg (h _ _ (by decide)), if_pos (by rfl)]; rfl
  · rw [if_neg (h _ _ (by decide)), if_neg (h _ _ (by decide))]; rfl
theorem getKeys_setKeys (v : Seed F M) (k : Fin 3 → B32) : getKeys (setKeys v k) = k := by
  funext j; fin_cases j <;> rfl
/-- The group of a key: `false` for the salt and the key of the dealer's link, which the seeds shared with the dealer give, and
`true` for the key of the exchange, which the seed of the two signers gives. -/
def grp (j : Fin 3) : Bool := decide (j = 2)
/-- The keys of a group. -/
def grpSlots : Bool → List (Fin 3) | false => [0, 1] | true => [2]
theorem mem_grpSlots {b : Bool} {j : Fin 3} : j ∈ grpSlots b ↔ grp j = b := by
  cases b <;> fin_cases j <;> simp [grpSlots, grp]
/-- The keys of a group of a seed. -/
def grpKeys (b : Bool) (v : Seed F M) : List B32 := (grpSlots b).map (getKeys v)
theorem getKeys_mem (v : Seed F M) (j : Fin 3) : getKeys v j ∈ grpKeys (grp j) v := List.mem_map_of_mem (mem_grpSlots.2 rfl)

variable (F M) in
/-- The calls to the host: an oracle at a point of the caller's choice; the seed at a place, read at the name of its own request
for a group of its keys, or not; and the digest or the MAC under the key of the seed at a place. -/
inductive KCall
  | pub (y : Call F M) | seed (n : Place) (own : Option Bool) | dig (n : Place) (s : Sid) (d : DigestIn F) | mac (n : Place) (m : MacIn F M)
variable (F M) in
/-- The answers of the host. -/
abbrev KReply : KCall F M → Type
  | .pub y => Call.Reply F M y | .seed .. => Seed F M | .dig .. => B64 | .mac .. => B32
/-- A read of a seed at the name of its own request. -/
def KCall.isOwn : KCall F M → Bool | .seed _ own => own.isSome | _ => false
/-- A call of the digest or the MAC under a key of the caller's choice. -/
def KCall.isKeyed : KCall F M → Bool | .pub (.digest ..) => true | .pub (.mac ..) => true | _ => false

variable (F M) in
/-- The state of `lazy`: the hidden seeds drawn, the places and groups read at their own name with their keys, the noted keys and
the table of the oracles. -/
structure LSt where
  (seeds : Place → Option (Seed F M)) (names : List (Place × Bool)) (hid fk : List B32) (T : Tab (Call.Reply F M))
variable (F M) in
/-- The state of `apart`: the hidden seeds drawn, the places and groups read at their own name, the noted keys, the table of the
oracles, and a private table for each place and group. -/
structure PSt where
  (seeds : Place → Option (Seed F M)) (names : List (Place × Bool)) (fk : List B32) (T : Tab (Call.Reply F M))
  (priv : Place × Bool → Tab (Call.Reply F M))
/-- A hidden seed is read. At the first read at its own name for a group, the place and group and their keys are listed. -/
def LSt.read (l : LSt F M) (n : Place) (own : Option Bool) (v : Seed F M) : LSt F M :=
  if own.isSome = true ∧ (n, own.getD false) ∉ l.names then
    { l with seeds := update l.seeds n (some v), names := l.names ++ [(n, own.getD false)],
             hid := l.hid ++ grpKeys (own.getD false) v }
  else { l with seeds := update l.seeds n (some v) }
/-- A hidden seed is read. At the first read at its own name for a group, the place and group are listed. -/
def PSt.read (t : PSt F M) (n : Place) (own : Option Bool) (v : Seed F M) : PSt F M :=
  if own.isSome = true ∧ (n, own.getD false) ∉ t.names then
    { t with seeds := update t.seeds n (some v), names := t.names ++ [(n, own.getD false)] }
  else { t with seeds := update t.seeds n (some v) }
/-- The keys that a read of a seed that is not hidden notes. -/
def noted (own : Option Bool) (v : Seed F M) : List B32 := match own with | some b => grpKeys b v | none => []

variable (Hid : Party → Prop) (kn : Place → Seed F M)
/-- Key `j` of the seed at a place, if the place is hidden and listed with the key's group, or if it is not hidden and the key is noted. -/
def LSt.keyAt (l : LSt F M) (n : Place) (j : Fin 3) : Option B32 :=
  if Hid n.1 then (if (n, grp j) ∈ l.names then (l.seeds n).map (getKeys · j) else none)
  else if getKeys (kn n) j ∈ l.fk then some (getKeys (kn n) j) else none
/-- **The host that answers as the oracles do.** A hidden seed is drawn at its first read and stored after `fix`; any other seed
is `kn` of its place, and its keys are noted at a read at its own name. A call under a key that `keyAt` lacks gets zero. -/
def lazy (fix : Place → Seed F M → Seed F M) : (x : KCall F M) → LSt F M → PMF (KReply F M x × LSt F M)
  | .pub y, l => (ro (ν F M) y l.T).map fun r => (r.1, { l with fk := l.fk ++ keyOf y, T := r.2 })
  | .seed n own, l =>
    if Hid n.1 then (held ((unif (Seed F M)).map (fix n)) (l.seeds n)).map fun v => (lab n.1 v, l.read n own v)
    else PMF.pure (lab n.1 (kn n), { l with fk := l.fk ++ noted own (kn n) })
  | .dig n s d, l => match l.keyAt Hid kn n 0 with
    | some k => (ro (ν F M) (.digest k s d) l.T).map fun r => (r.1, { l with T := r.2 })
    | none => PMF.pure (0, l)
  | .mac n m, l => match l.keyAt Hid kn n (macSlot m) with
    | some k => (ro (ν F M) (.mac k m) l.T).map fun r => (r.1, { l with T := r.2 })
    | none => PMF.pure (0, l)
/-- **The host with private tables.** As `lazy`, but a call under the key of a hidden seed goes to the private table of its
place, and the keys of hidden seeds are not read. -/
def apart : (x : KCall F M) → PSt F M → PMF (KReply F M x × PSt F M)
  | .pub y, t => (ro (ν F M) y t.T).map fun r => (r.1, { t with fk := t.fk ++ keyOf y, T := r.2 })
  | .seed n own, t =>
    if Hid n.1 then (held (unif (Seed F M)) (t.seeds n)).map fun v => (lab n.1 v, t.read n own v)
    else PMF.pure (lab n.1 (kn n), { t with fk := t.fk ++ noted own (kn n) })
  | .dig n s d, t =>
    if Hid n.1 then
      if (n, grp 0) ∈ t.names then (ro (ν F M) (.digest 0 s d) (t.priv (n, grp 0))).map fun r =>
        (r.1, { t with priv := update t.priv (n, grp 0) r.2 })
      else PMF.pure (0, t)
    else if getKeys (kn n) 0 ∈ t.fk then
      (ro (ν F M) (.digest (getKeys (kn n) 0) s d) t.T).map fun r => (r.1, { t with T := r.2 })
    else PMF.pure (0, t)
  | .mac n m, t =>
    if Hid n.1 then
      if (n, grp (macSlot m)) ∈ t.names then (ro (ν F M) (.mac 0 m) (t.priv (n, grp (macSlot m)))).map fun r =>
        (r.1, { t with priv := update t.priv (n, grp (macSlot m)) r.2 })
      else PMF.pure (0, t)
    else if getKeys (kn n) (macSlot m) ∈ t.fk then
      (ro (ν F M) (.mac (getKeys (kn n) (macSlot m)) m) t.T).map fun r => (r.1, { t with T := r.2 })
    else PMF.pure (0, t)

/-- Keys for each place. -/
abbrev KeyFun := Place × Fin 3 → B32
/-- A drawn seed takes the keys of its place. -/
def fixBy (κ : KeyFun) (n : Place) (v : Seed F M) : Seed F M := setKeys v fun j => κ (n, j)
/-- The keys of each place and group of a list. -/
def slots (names : List (Place × Bool)) : List (Place × Fin 3) := names.flatMap fun g => (grpSlots g.2).map (g.1, ·)

/-! ## The keys drawn before the run -/
theorem LSt.read_seeds (l : LSt F M) (n : Place) (own : Option Bool) (v : Seed F M) :
    (l.read n own v).seeds = update l.seeds n (some v) := by unfold LSt.read; split_ifs <;> rfl
theorem lazy_fix (fix fix' : Place → Seed F M → Seed F M) (x : KCall F M) (l : LSt F M)
    (e : ∀ n own, x = .seed n own → l.seeds n = none → Hid n.1 → fix n = fix' n) :
    lazy Hid kn fix x l = lazy Hid kn fix' x l := by
  cases x with
  | seed n own =>
    simp only [lazy]
    split_ifs with hH
    · rcases hn : l.seeds n with _ | v
      · rw [e n own rfl hn hH]
      · simp only [held]
    all_goals rfl
  | _ => rfl
theorem lazy_seeds (fix : Place → Seed F M → Seed F M) (x : KCall F M) (l : LSt F M) :
    ∀ r ∈ (lazy Hid kn fix x l).support, ∀ n, r.2.seeds n = none → l.seeds n = none := by
  intro r hr n hn
  cases x with
  | pub y => obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr; exact hn
  | seed m own =>
    simp only [lazy] at hr
    by_cases hH : Hid m.1
    · rw [if_pos hH] at hr
      obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
      rw [LSt.read_seeds] at hn
      by_cases h : n = m
      · subst h; simp at hn
      · rwa [update_of_ne h] at hn
    · rw [if_neg hH] at hr
      rw [(PMF.mem_support_pure_iff _ _).1 hr] at hn; exact hn
  | dig m s d =>
    simp only [lazy] at hr
    split at hr
    · obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr; exact hn
    · rw [(PMF.mem_support_pure_iff _ _).1 hr] at hn; exact hn
  | mac m i =>
    simp only [lazy] at hr
    split at hr
    · obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr; exact hn
    · rw [(PMF.mem_support_pure_iff _ _).1 hr] at hn; exact hn
/-- A run reads the keys only of places whose seed was not read before. -/
theorem lazy_congr {α : Type} (κ κ' : KeyFun) (q : Prog (KCall F M) (KReply F M) α) (l : LSt F M)
    (e : ∀ n, l.seeds n = none → ∀ j, κ (n, j) = κ' (n, j)) :
    lawWith (lazy Hid kn (fixBy κ)) q l = lawWith (lazy Hid kn (fixBy κ')) q l :=
  lawWith_congr (Inv := fun l : LSt F M => ∀ n, l.seeds n = none → ∀ j, κ (n, j) = κ' (n, j))
    (fun x l hl => lazy_fix Hid kn _ _ x l fun n _ _ hn _ => funext fun v => congrArg (setKeys v) (funext (hl n hn)))
    (fun x l hl r hr n hn => hl n (lazy_seeds Hid kn _ x l r hr n hn)) q e
/-- The keys of a seed drawn at one place may come from a uniform function, for a test that does not read it there. -/
theorem swap_keys (n : Place) (G : KeyFun → Seed F M → ℝ≥0∞)
    (hG : ∀ κ κ' v, (∀ m, m ≠ n → ∀ j, κ (m, j) = κ' (m, j)) → G κ v = G κ' v) :
    mean (unif (Seed F M)) (fun v => mean (unif KeyFun) fun κ => G κ v) =
      mean (unif KeyFun) fun κ => mean (unif (Seed F M)) fun v => G κ (fixBy κ n v) := by
  let e : KeyFun × Seed F M ≃ KeyFun × Seed F M := Function.Involutive.toPerm
    (fun x => (fun a => if a.1 = n then getKeys x.2 a.2 else x.1 a, fixBy x.1 n x.2)) fun x => by
      refine Prod.ext (funext fun a => ?_) ?_
      · by_cases h : a.1 = n
        · simp only [if_pos h, fixBy, getKeys_setKeys]; rw [← h]
        · simp only [if_neg h]
      · simp only [fixBy, if_true]; rfl
  calc _ = mean (unif KeyFun) fun κ => mean (unif (Seed F M)) fun v => G κ v := mean_comm _ _ _
    _ = mean (unif (KeyFun × Seed F M)) fun x => G x.1 x.2 := (mean_unif_prod fun x => G x.1 x.2).symm
    _ = mean (unif (KeyFun × Seed F M)) fun x => G (e x).1 (e x).2 := (mean_unif_equiv e fun x => G x.1 x.2).symm
    _ = mean (unif KeyFun) fun κ => mean (unif (Seed F M)) fun v => G (e (κ, v)).1 (e (κ, v)).2 :=
        mean_unif_prod fun x => G (e x).1 (e x).2
    _ = _ := congrArg _ (funext fun κ => congrArg _ (funext fun v => hG _ _ _ fun m hm j => if_neg hm))
/-- **The keys may be drawn before the run.** -/
theorem lazy_eager {α : Type} (q : Prog (KCall F M) (KReply F M) α) (l : LSt F M) (φ : α × LSt F M → ℝ≥0∞) :
    mean (lawWith (lazy Hid kn fun _ v => v) q l) φ =
      mean (unif KeyFun) fun κ => mean (lawWith (lazy Hid kn (fixBy κ)) q l) φ := by
  induction q generalizing l with
  | ret a => simp only [lawWith, mean_const]
  | draw m k ih =>
    simp only [lawWith, mean_bind]
    rw [mean_comm]
    exact congrArg _ (funext fun b => ih b l)
  | ask x k ih =>
    simp only [lawWith, mean_bind, ih]
    by_cases hx : ∃ n own, x = .seed n own ∧ l.seeds n = none ∧ Hid n.1
    · obtain ⟨n, own, rfl, hn, hH⟩ := hx
      simp only [lazy, hn, if_pos hH, held, mean_map]
      exact swap_keys n (fun κ v => mean (lawWith (lazy Hid kn (fixBy κ)) (k (lab n.1 v)) (l.read n own v)) φ)
        fun κ κ' v e => by
          rw [lazy_congr Hid kn κ κ' _ _ fun m hm => e m fun h => by subst h; simp [LSt.read_seeds] at hm]
    · rw [mean_comm]
      refine congrArg _ (funext fun κ => ?_)
      rw [lazy_fix Hid kn _ (fixBy κ) x l fun n own e hn hH => (hx ⟨n, own, e, hn, hH⟩).elim]

/-! ## Private tables until a key is met -/
theorem mem_slots {names : List (Place × Bool)} {a : Place × Fin 3} : a ∈ slots names ↔ (a.1, grp a.2) ∈ names := by
  obtain ⟨n, j⟩ := a
  simp only [slots, List.mem_flatMap, List.mem_map, mem_grpSlots, Prod.mk.injEq]
  exact ⟨fun ⟨⟨_, _⟩, hm, _, rfl, rfl, rfl⟩ => hm, fun h => ⟨_, h, j, rfl, rfl, rfl⟩⟩
theorem slots_append (names : List (Place × Bool)) (g : Place × Bool) :
    slots (names ++ [g]) = slots names ++ (grpSlots g.2).map (g.1, ·) := by
  simp [slots]
theorem slots_nodup {names : List (Place × Bool)} (h : names.Nodup) : (slots names).Nodup := by
  induction names with
  | nil => simp [slots]
  | cons g names ih =>
    obtain ⟨hn, h⟩ := List.nodup_cons.1 h
    have e : slots (g :: names) = (grpSlots g.2).map (g.1, ·) ++ slots names := by simp [slots]
    rw [e, List.nodup_append]
    refine ⟨by obtain ⟨n, _ | _⟩ := g <;> simp [grpSlots], ih h, fun a ha b hb e => hn ?_⟩
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 ha
    have := mem_slots.1 (e ▸ hb)
    rwa [mem_grpSlots.1 hj] at this

/-- The state of `lazy` under the keys `κ` is that of `apart` with the private tables merged at these keys. -/
structure Agree (κ : KeyFun) (l : LSt F M) (t : PSt F M) : Prop where
  seeds : ∀ n, l.seeds n = (t.seeds n).map (fixBy κ n)
  names : l.names = t.names
  hid : l.hid = (slots t.names).map κ
  fk : l.fk = t.fk
  drawn : ∀ g ∈ t.names, t.seeds g.1 ≠ none
  pub : ∀ z, (∀ k ∈ keyOf z, k ∉ l.hid) → l.T z = t.T z
  out : ∀ z, ∀ k ∈ keyOf z, k ∉ t.fk → t.T z = none
  dig : ∀ n, (n, grp 0) ∈ t.names → ∀ s d, l.T (.digest (κ (n, 0)) s d) = t.priv (n, grp 0) (.digest 0 s d)
  mac : ∀ n m, (n, grp (macSlot m)) ∈ t.names → l.T (.mac (κ (n, macSlot m)) m) = t.priv (n, grp (macSlot m)) (.mac 0 m)
  fresh : ∀ g ∉ t.names, t.priv g = fun _ => none
/-- A key of `κ` at a hidden place that was read meets another such key or a noted key. -/
def BadAt (κ : KeyFun) (t : PSt F M) : Prop := Met t.fk ((slots t.names).map κ)

theorem apart_grows (x : KCall F M) (t : PSt F M) : ∀ r ∈ (apart Hid kn x t).support,
    (r.2.names = t.names ∧ ∃ l, r.2.fk = t.fk ++ l ∧ l.length ≤ 2 * x.isOwn.toNat + x.isKeyed.toNat) ∨
      ∃ g, x.isOwn = true ∧ g ∉ t.names ∧ r.2.names = t.names ++ [g] ∧ r.2.fk = t.fk := by
  intro r hr
  have still : ∀ {t' : PSt F M} {P : Prop} {k : ℕ}, t'.names = t.names → t'.fk = t.fk →
      (t'.names = t.names ∧ ∃ l, t'.fk = t.fk ++ l ∧ l.length ≤ k) ∨ P := fun e e' => Or.inl ⟨e, [], by simp [e'], by simp⟩
  cases x with
  | pub y =>
    obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
    exact Or.inl ⟨rfl, keyOf y, rfl, by cases y <;> simp [keyOf, KCall.isKeyed]⟩
  | seed m own =>
    simp only [apart] at hr
    by_cases hH : Hid m.1
    · rw [if_pos hH] at hr
      obtain ⟨v, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
      simp only [PSt.read]
      split_ifs with h
      · exact Or.inr ⟨_, h.1, h.2, rfl, rfl⟩
      · exact still rfl rfl
    · rw [if_neg hH] at hr
      rw [(PMF.mem_support_pure_iff _ _).1 hr]
      exact Or.inl ⟨rfl, _, rfl, by rcases own with _ | _ | _ <;> simp [noted, grpKeys, grpSlots, KCall.isOwn, KCall.isKeyed]⟩
  | dig m s d =>
    simp only [apart] at hr
    split_ifs at hr
    · obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr; exact still rfl rfl
    · rw [(PMF.mem_support_pure_iff _ _).1 hr]; exact still rfl rfl
    · obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr; exact still rfl rfl
    · rw [(PMF.mem_support_pure_iff _ _).1 hr]; exact still rfl rfl
  | mac m i =>
    simp only [apart] at hr
    split_ifs at hr
    · obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr; exact still rfl rfl
    · rw [(PMF.mem_support_pure_iff _ _).1 hr]; exact still rfl rfl
    · obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr; exact still rfl rfl
    · rw [(PMF.mem_support_pure_iff _ _).1 hr]; exact still rfl rfl
theorem badAt_stays (κ : KeyFun) (x : KCall F M) (t : PSt F M) (h : BadAt κ t) :
    ∀ r ∈ (apart Hid kn x t).support, BadAt κ r.2 := by
  intro r hr
  unfold BadAt
  rcases apart_grows Hid kn x t r hr with ⟨h1, l, h2, -⟩ | ⟨n, -, -, h1, h2⟩
  · simpa [h1] using h.mono (fk' := r.2.fk) (fun k hk => h2 ▸ List.mem_append_left _ hk) []
  · rw [h1, h2, slots_append, List.map_append]
    exact h.mono (fun k hk => hk) _

variable {Hid kn}
/-- A call at a point whose key is no hidden key, on both public tables. -/
theorem Agree.public {κ : KeyFun} {l : LSt F M} {t : PSt F M} (a : Agree κ l t) (y : Call F M) (ks : List B32)
    (hy : ∀ k ∈ keyOf y, k ∉ l.hid) (hk : ∀ k ∈ keyOf y, k ∈ t.fk ++ ks) (v : Call.Reply F M y) :
    Agree κ { l with fk := l.fk ++ ks, T := update l.T y (some v) } { t with fk := t.fk ++ ks, T := update t.T y (some v) } where
  seeds := a.seeds
  hid := a.hid
  fk := congrArg (· ++ ks) a.fk
  names := a.names
  drawn := a.drawn
  pub z hz := by
    by_cases e : z = y
    · subst e; simp
    · simp only [update_of_ne e]; exact a.pub z hz
  out z k h1 h2 := by
    by_cases e : z = y
    · subst e; exact (h2 (hk k h1)).elim
    · simp only [update_of_ne e]; exact a.out z k h1 fun h => h2 (List.mem_append_left _ h)
  dig n hn s d := by
    have e : Call.digest (κ (n, 0)) s d ≠ y := fun e => hy (κ (n, 0)) (by rw [← e]; simp [keyOf])
      (a.hid ▸ List.mem_map_of_mem (mem_slots.2 hn))
    simp only [update_of_ne e]; exact a.dig n hn s d
  mac n m hn := by
    have e : Call.mac (κ (n, macSlot m)) m ≠ y := fun e => hy (κ (n, macSlot m)) (by rw [← e]; simp [keyOf])
      (a.hid ▸ List.mem_map_of_mem (mem_slots.2 hn))
    simp only [update_of_ne e]; exact a.mac n m hn
  fresh := a.fresh
theorem Agree.inj {κ : KeyFun} {t : PSt F M} (hb : ¬ BadAt κ t) {n m : Place} {j : Fin 3}
    (hn : (n, grp j) ∈ t.names) (hm : (m, grp j) ∈ t.names) (e : κ (n, j) = κ (m, j)) : n = m := by
  have nd : ((slots t.names).map κ).Nodup := by_contra fun h => hb (Or.inr h)
  exact congrArg Prod.fst (List.inj_on_of_nodup_map nd (mem_slots.2 hn) (mem_slots.2 hm) e)
theorem Agree.not_hid {κ : KeyFun} {l : LSt F M} {t : PSt F M} (a : Agree κ l t) (hb : ¬ BadAt κ t) {k : B32}
    (hk : k ∈ t.fk) : k ∉ l.hid := fun h => hb (Or.inl ⟨k, hk, a.hid ▸ h⟩)
/-- A call of the digest under a hidden key, on the table of the oracles and on the private table of its place. -/
theorem Agree.privDig {κ : KeyFun} {l : LSt F M} {t : PSt F M} (a : Agree κ l t) (hb : ¬ BadAt κ t) {n : Place}
    (hn : (n, grp 0) ∈ t.names) (s : Sid) (d : DigestIn F) (v : B64) :
    Agree κ { l with T := update l.T (.digest (κ (n, 0)) s d) (some v) }
      { t with priv := update t.priv (n, grp 0) (update (t.priv (n, grp 0)) (.digest 0 s d) (some v)) } where
  seeds := a.seeds
  hid := a.hid
  fk := a.fk
  names := a.names
  drawn := a.drawn
  pub z hz := by
    have e : z ≠ .digest (κ (n, 0)) s d := fun e => hz (κ (n, 0)) (by rw [e]; simp [keyOf])
      (a.hid ▸ List.mem_map_of_mem (mem_slots.2 hn))
    simp only [update_of_ne e]; exact a.pub z hz
  out := a.out
  dig m hm s' d' := by
    by_cases e : m = n
    · subst e
      by_cases e' : s' = s ∧ d' = d
      · obtain ⟨rfl, rfl⟩ := e'; simp only [update_self]
      · simp only [update_self]
        rw [update_of_ne (by simpa using e'), update_of_ne (by simpa using e')]
        exact a.dig m hm s' d'
    · have ne : Call.digest (F := F) (M := M) (κ (m, 0)) s' d' ≠ .digest (κ (n, 0)) s d := fun h =>
        e (Agree.inj hb hm hn (Call.digest.inj h).1)
      have e' : (m, grp 0) ≠ (n, grp 0) := fun h => e (Prod.mk.inj h).1
      simp only [update_of_ne e', update_of_ne ne]
      exact a.dig m hm s' d'
  mac m i hm := by
    have ne : ∀ k k', Call.mac (F := F) (M := M) k i ≠ .digest k' s d := fun _ _ h => by cases h
    by_cases e : (m, grp (macSlot i)) = (n, grp 0)
    · simp only [update_of_ne (ne _ _)]
      rw [a.mac m i hm, e, update_self, update_of_ne (ne _ _)]
    · simp only [update_of_ne e, update_of_ne (ne _ _)]; exact a.mac m i hm
  fresh m hm := by
    have e : m ≠ (n, grp 0) := fun e => hm (e ▸ hn)
    simp only [update_of_ne e]; exact a.fresh m hm
/-- A call of the MAC under a hidden key, on the table of the oracles and on the private table of its place. -/
theorem Agree.privMac {κ : KeyFun} {l : LSt F M} {t : PSt F M} (a : Agree κ l t) (hb : ¬ BadAt κ t) {n : Place}
    (i : MacIn F M) (hn : (n, grp (macSlot i)) ∈ t.names) (v : B32) :
    Agree κ { l with T := update l.T (.mac (κ (n, macSlot i)) i) (some v) }
      { t with priv := update t.priv (n, grp (macSlot i)) (update (t.priv (n, grp (macSlot i))) (.mac 0 i) (some v)) } where
  seeds := a.seeds
  hid := a.hid
  fk := a.fk
  names := a.names
  drawn := a.drawn
  pub z hz := by
    have e : z ≠ .mac (κ (n, macSlot i)) i := fun e => hz (κ (n, macSlot i)) (by rw [e]; simp [keyOf])
      (a.hid ▸ List.mem_map_of_mem (mem_slots.2 hn))
    simp only [update_of_ne e]; exact a.pub z hz
  out := a.out
  dig m hm s d := by
    have ne : ∀ k k', Call.digest (F := F) (M := M) k s d ≠ .mac k' i := fun _ _ h => by cases h
    by_cases e : (m, grp 0) = (n, grp (macSlot i))
    · simp only [update_of_ne (ne _ _)]
      rw [a.dig m hm s d, e, update_self, update_of_ne (ne _ _)]
    · simp only [update_of_ne e, update_of_ne (ne _ _)]; exact a.dig m hm s d
  mac m i' hm := by
    by_cases e' : i' = i
    · subst e'
      by_cases e : m = n
      · subst e; simp only [update_self]
      · have ne : Call.mac (F := F) (M := M) (κ (m, macSlot i')) i' ≠ .mac (κ (n, macSlot i')) i' := fun h =>
          e (Agree.inj hb hm hn (Call.mac.inj h).1)
        have e' : (m, grp (macSlot i')) ≠ (n, grp (macSlot i')) := fun h => e (Prod.mk.inj h).1
        simp only [update_of_ne e', update_of_ne ne]
        exact a.mac m i' hm
    · have ne : ∀ k k', Call.mac (F := F) (M := M) k i' ≠ .mac k' i := fun _ _ h => e' (Call.mac.inj h).2
      by_cases e : (m, grp (macSlot i')) = (n, grp (macSlot i))
      · simp only [update_of_ne (ne _ _)]
        rw [a.mac m i' hm, e, update_self, update_of_ne (ne _ _)]
      · simp only [update_of_ne e, update_of_ne (ne _ _)]; exact a.mac m i' hm
  fresh m hm := by
    have e : m ≠ (n, grp (macSlot i)) := fun e => hm (e ▸ hn)
    simp only [update_of_ne e]; exact a.fresh m hm
/-- A read of a hidden seed, after which no key is met. -/
theorem Agree.hidden {κ : KeyFun} {l : LSt F M} {t : PSt F M} (a : Agree κ l t) (n : Place) (own : Option Bool) (v : Seed F M)
    (hb : ¬ BadAt κ (t.read n own v)) : Agree κ (l.read n own (fixBy κ n v)) (t.read n own v) := by
  have sd : ∀ m, update l.seeds n (some (fixBy κ n v)) m = (update t.seeds n (some v) m).map (fixBy κ m) := fun m => by
    by_cases e : m = n
    · subst e; simp only [update_self, Option.map_some]
    · simp only [update_of_ne e]; exact a.seeds m
  have dr : ∀ g : Place × Bool, g ∈ t.names ∨ g.1 = n → update t.seeds n (some v) g.1 ≠ none := fun g hg => by
    by_cases e : g.1 = n
    · rw [e]; simp
    · rw [update_of_ne e]; exact a.drawn g (hg.resolve_right e)
  by_cases h : own.isSome = true ∧ (n, own.getD false) ∉ t.names
  swap
  · simp only [LSt.read, PSt.read, a.names, if_neg h]
    exact ⟨sd, rfl, a.hid, a.fk, fun m hm => dr m (Or.inl hm), a.pub, a.out, a.dig, a.mac, a.fresh⟩
  simp only [PSt.read, if_pos h] at hb
  simp only [LSt.read, PSt.read, a.names, if_pos h]
  generalize own.getD false = b at *
  have hhid : l.hid ++ grpKeys b (fixBy κ n v) = (slots (t.names ++ [(n, b)])).map κ := by
    rw [slots_append, List.map_append, a.hid, List.map_map, grpKeys, fixBy, getKeys_setKeys]; rfl
  have nd : (l.hid ++ grpKeys b (fixBy κ n v)).Nodup := by_contra fun h => hb (Or.inr (hhid ▸ h))
  have mem : ∀ j, grp j = b → κ (n, j) ∈ grpKeys b (fixBy κ n v) := fun j e => by
    have := getKeys_mem (fixBy κ n v) j; rwa [e, fixBy, getKeys_setKeys] at this
  have empty : ∀ z j, grp j = b → keyOf z = [κ (n, j)] → l.T z = none := fun z j ej e => by
    rw [a.pub z fun k hk h => (List.nodup_append.1 nd).2.2 k h k (by rw [e, List.mem_singleton] at hk; exact hk ▸ mem j ej) rfl]
    exact a.out z (κ (n, j)) (by rw [e]; simp) fun h => hb (Or.inl ⟨_, h, hhid ▸ List.mem_append_right _ (mem j ej)⟩)
  refine ⟨sd, rfl, hhid, a.fk, fun g hg => dr g ?_, fun z hz => ?_, a.out, fun m hm s d => ?_,
    fun m i hm => ?_, fun m hm => a.fresh m fun h => hm (List.mem_append_left _ h)⟩
  · exact (List.mem_append.1 hg).imp id fun e => by rw [List.mem_singleton.1 e]
  · exact a.pub z fun k hk h => hz k hk (List.mem_append_left _ h)
  · rcases List.mem_append.1 hm with hm | hm
    · exact a.dig m hm s d
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (List.mem_singleton.1 hm)
      rw [a.fresh _ h.2]; exact empty _ 0 rfl rfl
  · rcases List.mem_append.1 hm with hm | hm
    · exact a.mac m i hm
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (List.mem_singleton.1 hm)
      rw [a.fresh _ h.2]; exact empty _ _ rfl rfl
theorem Agree.keyAt {κ : KeyFun} {l : LSt F M} {t : PSt F M} (a : Agree κ l t) (n : Place) (j : Fin 3) :
    l.keyAt Hid kn n j = if Hid n.1 then (if (n, grp j) ∈ t.names then some (κ (n, j)) else none)
      else if getKeys (kn n) j ∈ t.fk then some (getKeys (kn n) j) else none := by
  unfold LSt.keyAt
  rw [a.names, a.fk, a.seeds]
  split_ifs with h1 h2 <;> try rfl
  obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.1 (a.drawn _ h2)
  simp only [hv, Option.map_some, fixBy, getKeys_setKeys]
theorem held_map {A B : Type} (μ : PMF A) (f : A → B) (o : Option A) : held (μ.map f) (o.map f) = (held μ o).map f := by
  cases o
  · rfl
  · exact (PMF.pure_map _ _).symm

/-- One step of the two hosts: equal answers and merged tables, unless a key is met. -/
theorem agree_step (κ : KeyFun) (x : KCall F M) (l : LSt F M) (t : PSt F M) (a : Agree κ l t) (hb : ¬ BadAt κ t) :
    Below (fun r r' => BadAt κ r'.2 ∨ (r.1 = r'.1 ∧ Agree κ r.2 r'.2)) (lazy Hid kn (fixBy κ) x l) (apart Hid kn x t) := by
  cases x with
  | pub y =>
    by_cases hy : ∀ k ∈ keyOf y, k ∉ l.hid
    · simp only [lazy, apart, ro_held, PMF.map_comp, a.pub y hy]
      exact Below.same _ fun v => Or.inr ⟨rfl, a.public y _ hy (fun k hk => List.mem_append_right _ hk) v⟩
    · refine Below.of_forall fun r hr _ => Or.inl ?_
      obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
      push Not at hy
      obtain ⟨k, h1, h2⟩ := hy
      exact Or.inl ⟨k, List.mem_append_right _ h1, a.hid ▸ h2⟩
  | seed n own =>
    simp only [lazy, apart]
    by_cases hH : Hid n.1
    · rw [if_pos hH, if_pos hH, a.seeds, held_map, PMF.map_comp]
      refine Below.same _ fun v => ?_
      by_cases hb' : BadAt κ (t.read n own v)
      · exact Or.inl hb'
      · exact Or.inr ⟨rfl, a.hidden n own v hb'⟩
    · rw [if_neg hH, if_neg hH]
      exact Below.pure (Or.inr ⟨rfl, a.seeds, a.names, a.hid, by simp only [a.fk], a.drawn, a.pub,
        fun z k h1 h2 => a.out z k h1 fun h => h2 (List.mem_append_left _ h), a.dig, a.mac, a.fresh⟩)
  | dig n s d =>
    simp only [lazy, apart, a.keyAt]
    split_ifs with hH hm hk
    · simp only [ro_held, PMF.map_comp, a.dig n hm s d]
      exact Below.same _ fun w => Or.inr ⟨rfl, a.privDig hb hm s d w⟩
    · exact Below.pure (Or.inr ⟨rfl, a⟩)
    · have hk' : ∀ k ∈ keyOf (F := F) (M := M) (.digest (getKeys (kn n) 0) s d), k ∈ t.fk := fun k h =>
        List.mem_singleton.1 h ▸ hk
      simp only [ro_held, PMF.map_comp, a.pub _ fun k h => a.not_hid hb (hk' k h)]
      refine Below.same _ fun w => Or.inr ⟨rfl, ?_⟩
      simpa using a.public _ [] (fun k h => a.not_hid hb (hk' k h)) (by simpa using hk') w
    · exact Below.pure (Or.inr ⟨rfl, a⟩)
  | mac n i =>
    simp only [lazy, apart, a.keyAt]
    split_ifs with hH hm hk
    · simp only [ro_held, PMF.map_comp, a.mac n i hm]
      exact Below.same _ fun w => Or.inr ⟨rfl, a.privMac hb i hm w⟩
    · exact Below.pure (Or.inr ⟨rfl, a⟩)
    · have hk' : ∀ k ∈ keyOf (F := F) (M := M) (.mac (getKeys (kn n) (macSlot i)) i), k ∈ t.fk := fun k h =>
        List.mem_singleton.1 h ▸ hk
      simp only [ro_held, PMF.map_comp, a.pub _ fun k h => a.not_hid hb (hk' k h)]
      refine Below.same _ fun w => Or.inr ⟨rfl, ?_⟩
      simpa using a.public _ [] (fun k h => a.not_hid hb (hk' k h)) (by simpa using hk') w
    · exact Below.pure (Or.inr ⟨rfl, a⟩)

/-! ## The count -/
/-- The first state of `lazy`. -/
def LSt.init : LSt F M := ⟨fun _ => none, [], [], [], fun _ => none⟩
/-- The first state of `apart`. -/
def PSt.init : PSt F M := ⟨fun _ => none, [], [], fun _ => none, fun _ _ => none⟩
theorem card_B32 : (Fintype.card B32 : ℝ≥0∞) = 2 ^ 256 := by
  rw [Fintype.card_fun, ZMod.card, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
/-- The listed places and groups are distinct, their keys are at most `h`, and with the distinct noted keys at most `h + m`. -/
structure PSt.Small (t : PSt F M) (h m : ℕ) : Prop where
  nodup : t.names.Nodup
  hid : (slots t.names).length ≤ h
  all : (slots t.names).length + t.fk.dedup.length ≤ h + m
/-- Keys drawn after the run meet with chance at most that of the counts of the last state. -/
theorem PSt.Small.met {t : PSt F M} {h m : ℕ} (s : t.Small h m) :
    mean (unif KeyFun) (fun κ => ind (BadAt κ t)) ≤ (h * (h + m) : ℕ) / 2 ^ 256 := by
  have e : ∀ κ, BadAt κ t ↔ Met t.fk.dedup ((slots t.names).map κ) := fun κ => by simp only [BadAt, Met, List.mem_dedup]
  simp only [e]
  refine (met_unif _ _ (slots_nodup s.nodup)).trans ?_
  rw [card_B32, ← Nat.cast_add, ← Nat.cast_mul]
  exact ENNReal.div_le_div_right (Nat.cast_le.2 (Nat.mul_le_mul s.hid s.all)) _
variable (Hid kn)
/-- Each listed place and group is listed once, is hidden and lies in `G`; each noted key lies in `ks` or is a key of a place and
group of `G` that is not hidden. -/
structure Covers (G : List (Place × Bool)) (ks : List B32) (t : PSt F M) : Prop where
  nodup : t.names.Nodup
  names : ∀ g ∈ t.names, Hid g.1.1 ∧ g ∈ G
  fk : ∀ k ∈ t.fk, k ∈ ks ∨ ∃ g ∈ G, ¬ Hid g.1.1 ∧ k ∈ grpKeys g.2 (kn g.1)
/-- A call that may list or note a key outside `G`: a read of a seed at its own name for a place and group not in `G`, or a call
under a key of the caller's choice. -/
def KCall.outside (G : List (Place × Bool)) : KCall F M → Bool
  | .seed n (some b) => decide ((n, b) ∉ G)
  | x => x.isKeyed
variable {Hid kn}
theorem covers_init (G : List (Place × Bool)) (ks : List B32) : Covers Hid kn G ks PSt.init :=
  ⟨List.nodup_nil, by simp [PSt.init], by simp [PSt.init]⟩
theorem Covers.mono {G G' : List (Place × Bool)} {ks ks' : List B32} {t : PSt F M} (h : Covers Hid kn G ks t)
    (hG : ∀ g ∈ G, g ∈ G') (hk : ∀ k ∈ ks, k ∈ ks') : Covers Hid kn G' ks' t :=
  ⟨h.nodup, fun g e => ⟨(h.names g e).1, hG g (h.names g e).2⟩, fun k e => (h.fk k e).imp (hk k)
    fun ⟨g, h1, h2⟩ => ⟨g, hG g h1, h2⟩⟩
theorem length_slots_filter (p : Place × Bool → Bool) (G : List (Place × Bool)) :
    (slots (G.filter p)).length + (slots (G.filter fun g => !p g)).length = (slots G).length := by
  induction G with
  | nil => rfl
  | cons g G ih =>
    simp only [slots] at ih ⊢
    cases hp : p g <;> simp [List.filter_cons, hp] at ih ⊢ <;> omega
/-- A state that `G` and `ks` cover has at most the keys of `G` listed, and at most these and `ks` listed or noted. -/
theorem Covers.small {G : List (Place × Bool)} {ks : List B32} {t : PSt F M} (h : Covers Hid kn G ks t) :
    t.Small (slots G).length ks.length := by
  have split := length_slots_filter (fun g => decide (Hid g.1.1)) G
  have h1 : (slots t.names).length ≤ (slots (G.filter fun g => decide (Hid g.1.1))).length :=
    ((slots_nodup h.nodup).subperm fun a ha => mem_slots.2 (List.mem_filter.2
      ⟨(h.names _ (mem_slots.1 ha)).2, decide_eq_true (h.names _ (mem_slots.1 ha)).1⟩)).length_le
  have h2 : t.fk.dedup.length ≤ (ks ++ (slots (G.filter fun g => !decide (Hid g.1.1))).map
      fun a => getKeys (kn a.1) a.2).length := by
    refine ((List.nodup_dedup _).subperm fun k hk => ?_).length_le
    rcases h.fk k (List.mem_dedup.1 hk) with e | ⟨g, h1, h2, h3⟩
    · exact List.mem_append_left _ e
    · obtain ⟨j, hj, rfl⟩ := List.mem_map.1 h3
      refine List.mem_append_right _ (List.mem_map.2 ⟨(g.1, j), mem_slots.2 (List.mem_filter.2 ⟨?_, by simpa using h2⟩), rfl⟩)
      rw [mem_grpSlots.1 hj]; exact h1
  rw [List.length_append, List.length_map] at h2
  exact ⟨h.nodup, by omega, by omega⟩
/-- A call at a point of the caller's choice notes its key. -/
theorem Covers.pub {G : List (Place × Bool)} {ks : List B32} {t : PSt F M} (h : Covers Hid kn G ks t) (y : Call F M) :
    ∀ r ∈ (apart Hid kn (.pub y) t).support, Covers Hid kn G (ks ++ keyOf y) r.2 := by
  intro r hr
  obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
  exact ⟨h.nodup, h.names, fun k e => (List.mem_append.1 e).elim
    (fun e => (h.fk k e).imp_left (List.mem_append_left _)) fun e => Or.inl (List.mem_append_right _ e)⟩
/-- A call that is not outside `G` keeps the cover. -/
theorem Covers.step {G : List (Place × Bool)} {ks : List B32} (x : KCall F M) (t : PSt F M) (hx : x.outside G = false)
    (h : Covers Hid kn G ks t) : ∀ r ∈ (apart Hid kn x t).support, Covers Hid kn G ks r.2 := by
  intro r hr
  have still : ∀ {t' : PSt F M}, t'.names = t.names → t'.fk = t.fk → Covers Hid kn G ks t' := fun e e' =>
    ⟨e ▸ h.nodup, e ▸ h.names, e' ▸ h.fk⟩
  cases x with
  | pub y =>
    have e : keyOf y = [] := by cases y <;> first | rfl | simp [KCall.outside, KCall.isKeyed] at hx
    simpa only [e, List.append_nil] using h.pub y r hr
  | seed n own =>
    have hG : ∀ b, own = some b → (n, b) ∈ G := fun b e => by subst e; simpa [KCall.outside] using hx
    simp only [apart] at hr
    by_cases hH : Hid n.1
    · rw [if_pos hH] at hr
      obtain ⟨v, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
      simp only [PSt.read]
      split_ifs with e
      swap
      · exact still rfl rfl
      obtain ⟨b, rfl⟩ := Option.isSome_iff_exists.1 e.1
      refine ⟨List.nodup_append.2 ⟨h.nodup, List.nodup_singleton _, fun a ha b' hb e' => e.2 ?_⟩, fun g hg => ?_, h.fk⟩
      · rw [← List.mem_singleton.1 hb, ← e']; exact ha
      · rcases List.mem_append.1 hg with hg | hg
        · exact h.names g hg
        · rw [List.mem_singleton.1 hg]; exact ⟨hH, hG b rfl⟩
    · rw [if_neg hH] at hr
      rw [(PMF.mem_support_pure_iff _ _).1 hr]
      refine ⟨h.nodup, h.names, fun k e => (List.mem_append.1 e).elim (h.fk k) fun e => ?_⟩
      rcases own with _ | b
      · cases e
      · exact Or.inr ⟨(n, b), hG b rfl, hH, e⟩
  | dig m s d =>
    simp only [apart] at hr
    split_ifs at hr
    · obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr; exact still rfl rfl
    · rw [(PMF.mem_support_pure_iff _ _).1 hr]; exact h
    · obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr; exact still rfl rfl
    · rw [(PMF.mem_support_pure_iff _ _).1 hr]; exact h
  | mac m i =>
    simp only [apart] at hr
    split_ifs at hr
    · obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr; exact still rfl rfl
    · rw [(PMF.mem_support_pure_iff _ _).1 hr]; exact h
    · obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr; exact still rfl rfl
    · rw [(PMF.mem_support_pure_iff _ _).1 hr]; exact h
variable (Hid kn)
theorem agree_init (κ : KeyFun) : Agree (F := F) (M := M) κ LSt.init PSt.init :=
  ⟨fun _ => rfl, rfl, rfl, rfl, by simp [PSt.init], fun _ _ => rfl, fun _ _ _ _ => rfl,
    by simp [PSt.init], by simp [PSt.init], fun _ _ => rfl⟩
/-- An event of a program's result is as likely under `lazy` as under `apart`, up to the chance that a key is met, for a program
whose runs under `apart` end with at most `h` listed keys, and at most `h + m` with the distinct noted keys. -/
theorem lazy_apart {α : Type} (q : Prog (KCall F M) (KReply F M) α) {h m : ℕ}
    (hq : ∀ r ∈ (lawWith (apart Hid kn) q PSt.init).support, r.2.Small h m) (Ev : α → Prop) :
    mean (lawWith (lazy Hid kn fun _ v => v) q LSt.init) (fun r => ind (Ev r.1)) ≤
      mean (lawWith (apart Hid kn) q PSt.init) (fun r => ind (Ev r.1)) + (h * (h + m) : ℕ) / 2 ^ 256 := by
  rw [lazy_eager]
  refine le_trans ?_ (add_le_add le_rfl (mean_le _ fun r hr => (hq r hr).met))
  rw [mean_comm (lawWith (apart Hid kn) q PSt.init), ← mean_const (unif KeyFun) (mean (lawWith (apart Hid kn) q PSt.init) _),
    ← mean_add]
  refine mean_mono _ fun κ _ => ?_
  rw [← mean_add]
  refine below_until_bad (Rel := Agree κ) (badAt_stays Hid kn κ) (agree_step κ) q (agree_init κ) _ _ fun r r' e => ?_
  rcases e with e | e
  · rw [ind_pos e]; exact (ind_le_one _).trans le_add_self
  · rw [e]; exact le_self_add
/-- **The chance that a key is met.** For a program whose runs under `apart` end with at most `h` listed keys of hidden seeds, and
at most `h + m` with the distinct noted keys, a listed key meets another or a noted key under `lazy` with chance at most
`h (h + m) / 2^256`. -/
theorem lazy_met {α : Type} (q : Prog (KCall F M) (KReply F M) α) {h m : ℕ}
    (hq : ∀ r ∈ (lawWith (apart Hid kn) q PSt.init).support, r.2.Small h m) :
    mean (lawWith (lazy Hid kn fun _ v => v) q LSt.init) (fun r => ind (Met r.2.fk r.2.hid)) ≤ (h * (h + m) : ℕ) / 2 ^ 256 := by
  rw [lazy_eager]
  refine le_trans ?_ (mean_le (lawWith (apart Hid kn) q PSt.init) fun r hr => (hq r hr).met)
  rw [mean_comm]
  refine mean_mono _ fun κ _ => until_bad (Rel := Agree κ) (E := fun l => Met l.fk l.hid) (badAt_stays Hid kn κ)
    (agree_step κ) (fun l t a h => ?_) q ?_
  · unfold BadAt; rwa [← a.fk, ← a.hid]
  · exact agree_init κ
end Nunatak.Engine.Slips
