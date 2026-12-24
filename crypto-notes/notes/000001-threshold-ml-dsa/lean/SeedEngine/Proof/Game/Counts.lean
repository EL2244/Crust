import SeedEngine.Proof.Game.ToIdealCountsFront
import SeedEngine.Proof.Game.ClashTools
import SeedEngine.Proof.Game.MendFew
/-! The counts of a run. -/
noncomputable section
namespace SeedEngine.Proof.Game
open Common Finset Function Classical Setting
open scoped ENNReal
variable {G : Setting} [G.Chosen] {X : G.Profile} {M : G.Program → G.Matching}

namespace Count
/-- A quantity that grows by 1 at calls of one class and by `k` at calls of another, on the states of an invariant. -/
theorem grows_two {Q α σ : Type} {R : Q → Type} {h : (x : Q) → σ → PMF (R x × σ)} {Inv : σ → Prop} {μ : σ → ℕ}
    {o o' : Q → Bool} {k : ℕ}
    (hh : ∀ x s, Inv s → ∀ r ∈ (h x s).support, Inv r.2 ∧ μ r.2 ≤ μ s + ((o x).toNat + k * (o' x).toNat))
    {p : Prog Q R α} {m m' : ℕ} (hp : p.Calls o m) (hp' : p.Calls o' m') {s : σ} (hs : Inv s) :
    ∀ r ∈ (lawWith h p s).support, μ r.2 ≤ μ s + (m + k * m') := by
  induction p generalizing s m m' with
  | ret a => intro r hr; rw [mem_lawWith_pure.1 hr]; exact Nat.le_add_right _ _
  | draw l f ih =>
    intro r hr; obtain ⟨b, -, hb⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr; exact ih b (hp b) (hp' b) hs r hb
  | ask x f ih =>
    intro r hr
    obtain ⟨y, hy, hb⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
    have h₁ := ih y.1 (hp.2 _) (hp'.2 _) (hh x s hs y hy).1 r hb
    have h₂ := (hh x s hs y hy).2
    have h₃ := hp.1
    have h₄ : k * (o' x).toNat + k * (m' - (o' x).toNat) = k * m' := by rw [← Nat.mul_add, Nat.add_sub_cancel' hp'.1]
    omega

theorem grows_one {Q α σ : Type} {R : Q → Type} {h : (x : Q) → σ → PMF (R x × σ)} {μ : σ → ℕ} {o : Q → Bool}
    (hh : ∀ x s, ∀ r ∈ (h x s).support, μ r.2 ≤ μ s + (o x).toNat) {p : Prog Q R α} {m : ℕ} (hp : p.Calls o m) (s : σ) :
    ∀ r ∈ (lawWith h p s).support, μ r.2 ≤ μ s + m := fun r hr => by
  simpa using grows_two (Inv := fun _ => True) (o' := o) (k := 0) (fun x s _ r hr => ⟨trivial, by simpa using hh x s r hr⟩)
    hp hp trivial r hr

/-! ## The tape -/

/-- All calls of the hash so far. -/
def ticks (s : Tape G) : ℕ := s.names + s.chains + s.links + s.coins

def lowHash : Low G → Bool
  | .hash _ => true
  | _ => false

def lowSalt : Low G → Bool
  | .salt _ => true
  | _ => false

theorem tape_ticks (c : Low G) (s : Tape G) : ∀ r ∈ (tape X c s).support, ticks r.2 ≤ ticks s + (lowHash c).toNat := by
  intro r hr
  cases c with
  | hash z =>
    obtain ⟨y, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
    cases z <;> simp only [ticks, Tape.tick, lowHash, Bool.toNat_true] <;> omega
  | salt => obtain ⟨y, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr; exact le_rfl
  | mark t =>
    rw [(PMF.mem_support_pure_iff _ _).1 hr]
    dsimp only
    split <;> exact le_rfl
  | seen z => rw [(PMF.mem_support_pure_iff _ _).1 hr]; exact le_rfl

theorem tape_drawn (c : Low G) (s : Tape G) : ∀ r ∈ (tape X c s).support, r.2.drawn ≤ s.drawn + (lowSalt c).toNat := by
  intro r hr
  cases c with
  | hash z =>
    obtain ⟨y, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
    cases z <;> exact le_rfl
  | salt => obtain ⟨y, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr; exact le_rfl
  | mark t =>
    rw [(PMF.mem_support_pure_iff _ _).1 hr]
    dsimp only
    split <;> exact le_rfl
  | seen z => rw [(PMF.mem_support_pure_iff _ _).1 hr]; exact le_rfl

/-! ## The functionality -/

def userStarts : G.User → Bool
  | .start .. => true
  | _ => false

def userDraws : G.User → Bool
  | .draw _ => true
  | _ => false

/-- The names with a record. -/
def filed (s : G.Func) : Finset G.Dg := {rid | (s.records rid).isSome}

theorem filed_update {s s' : G.Func} {rid : G.Dg} {B : G.Record} (e : s'.records = update s.records rid (some B)) :
    filed s' ⊆ insert rid (filed s) := fun n hn => by
  by_cases h : n = rid
  · exact h ▸ mem_insert_self _ _
  · rw [filed, mem_filter, e, update_of_ne h] at hn
    exact mem_insert_of_mem (mem_filter.2 hn)

theorem filed_again {s s' : G.Func} {rid : G.Dg} {B B' : G.Record} (h₀ : s.records rid = some B')
    (e : s'.records = update s.records rid (some B)) : filed s' ≤ filed s :=
  (filed_update e).trans (insert_subset (by simp [filed, h₀]) Subset.rfl)

theorem user_calls (c : G.User) (s : G.Func) : (user X c s).Calls (fun _ => true) (userStarts c).toNat := by
  cases c with
  | draw i =>
    rw [user]
    split
    · exact (Prog.Calls.sample _ _).map
    · trivial
  | start i x priv =>
    rw [user]
    split
    · trivial
    · split
      · exact ⟨le_rfl, fun _ => trivial⟩
      · trivial
  | _ => trivial

theorem user_filed (c : G.User) (s : G.Func) (hc : userStarts c = false) :
    Common.Leaves (fun r => filed r.2 ≤ filed s) (user X c s) := by
  cases c with
  | draw i =>
    rw [user]
    split
    · exact Ends.map _ fun _ => le_rfl
    · exact le_rfl
  | start i x priv => cases hc
  | _ => exact le_rfl

theorem adversary_calls (c : G.Adv) (s : G.Func) : (adversary M c s).Calls (fun _ => true) (hashes c).toNat := by
  cases c with
  | hash z => exact ⟨le_rfl, fun _ => trivial⟩
  | enter i n e offset =>
    rw [adversary]
    repeat' split
    all_goals first | trivial | exact (Prog.Calls.sample _ _).map
  | _ => trivial

theorem adversary_filed (c : G.Adv) (s : G.Func) : Common.Leaves (fun r => filed r.2 ≤ filed s) (adversary M c s) := by
  cases c with
  | hash z => exact fun _ => le_rfl
  | enter i n e offset =>
    rw [adversary]
    split
    · split
      · next h =>
        split
        · split
          · exact Ends.map _ fun _ => filed_again h rfl
          · exact le_rfl
        · exact le_rfl
      · exact le_rfl
    · exact le_rfl
  | go i n =>
    rw [adversary]
    refine Ends.pure ?_
    dsimp only
    repeat' split
    all_goals exact le_rfl
  | name rid e =>
    rw [adversary]
    refine Ends.pure ?_
    dsimp only
    split
    · next h =>
      split
      · exact filed_again h rfl
      · exact le_rfl
    · exact le_rfl
  | spoil rid =>
    rw [adversary]
    refine Ends.pure ?_
    split
    · next h =>
      split
      · exact filed_again h rfl
      · exact le_rfl
    · exact le_rfl
  | judge i n o =>
    rw [adversary]
    refine Ends.pure ?_
    dsimp only
    split
    · split
      · next h =>
        split
        · split
          · exact filed_again h rfl
          · exact le_rfl
        · exact le_rfl
      · exact le_rfl
    all_goals exact le_rfl
  | _ => exact le_rfl

/-! ## The helper -/

theorem lift_hash {α : Type} {p : Prog G.Hash (Hash.Ans G) α} {m : ℕ} (hp : p.Calls (fun _ => true) m) :
    (lift p).Calls lowHash m := by
  simpa [lift] using Prog.Calls.via (o' := lowHash) (g := fun z => call (Low.hash z)) (k := 1) (fun _ => Prog.Calls.call_one _) hp

theorem lift_salt {α : Type} (p : Prog G.Hash (Hash.Ans G) α) (m : ℕ) : (lift p).Calls lowSalt m :=
  (Prog.Calls.via (o' := lowSalt) (g := fun z => call (Low.hash z)) (k := 0) (fun _ => Prog.Calls.call_zero rfl _)
    (Prog.Calls.none p 0)).mono (Nat.zero_le _)

theorem vault_hash (c : Ext G) (s : Vault G) : (vault X M true c s).Calls lowHash (marks true userStarts c).toNat := by
  refine Prog.Calls.map ?_
  rcases c with (c | c) | c
  · cases c with
    | draw i =>
      rw [vault₀]
      exact Prog.Calls.ite (Prog.Calls.call_zero rfl _).map trivial
    | _ => exact (lift_hash (user_calls _ _)).map
  · exact (lift_hash (adversary_calls _ _)).map
  · cases c with
    | sides k => exact (Prog.Calls.call_zero rfl _).map
    | reveal rid S v z ask => exact ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩
    | world rid test => exact (Prog.Calls.sample _ _).map

theorem vault_salt (c : Ext G) (s : Vault G) : (vault X M true c s).Calls lowSalt (marks false userDraws c).toNat := by
  refine Prog.Calls.map ?_
  rcases c with (c | c) | c
  · cases c with
    | draw i =>
      rw [vault₀]
      exact Prog.Calls.ite (Prog.Calls.call_one _).map trivial
    | _ => exact (lift_salt _ _).map
  · exact (lift_salt _ _).map
  · cases c with
    | sides k => exact (Prog.Calls.call_zero rfl _).map
    | reveal rid S v z ask => exact ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩
    | world rid test => exact (Prog.Calls.sample _ _).map

theorem vault_filed (c : Ext G) (s : Vault G) (hc : marks false userStarts c = false) :
    Common.Leaves (fun r => filed r.2.F ≤ filed s.F) (vault X M true c s) := by
  refine Ends.map' (P := fun r => filed r.2.F ≤ filed s.F) ?_ fun _ h => h
  rcases c with (c | c) | c
  · cases c with
    | draw i =>
      rw [vault₀]
      split
      · exact Ends.map _ fun _ => le_rfl
      · exact le_rfl
    | _ => exact Ends.map' (Ends.via (user_filed _ _ (by exact hc)) _) fun _ h => h
  · exact Ends.map' (Ends.via (adversary_filed _ _) _) fun _ h => h
  · cases c with
    | sides k => exact Ends.map _ fun _ => le_rfl
    | reveal rid S v z ask => exact Ends.seq _ fun _ => Ends.seq _ fun _ => Ends.seq _ fun _ => le_rfl
    | world rid test => exact Ends.map _ fun _ => le_rfl

theorem inner_ticks (c : Ext G) (s : Vault G × Tape G) :
    ∀ r ∈ (inner X M true c s).support, ticks r.2.2 ≤ ticks s.2 + (marks true userStarts c).toNat := fun r hr => by
  obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
  exact grows_one tape_ticks (vault_hash c s.1) s.2 y hy

theorem inner_drawn (c : Ext G) (s : Vault G × Tape G) :
    ∀ r ∈ (inner X M true c s).support, r.2.2.drawn ≤ s.2.drawn + (marks false userDraws c).toNat := fun r hr => by
  obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
  exact grows_one tape_drawn (vault_salt c s.1) s.2 y hy

/-- Each name with a record is the digest of an input in `S`. -/
def Named (S : Finset G.Name) (s : Vault G × Tape G) : Prop := ∀ rid ∈ filed s.1.F, ∃ x ∈ S, s.2.tab (.name x) = some rid

theorem Named.card {S : Finset G.Name} {s : Vault G × Tape G} (h : Named S s) : #(filed s.1.F) ≤ #S := by
  refine (card_le_card (t := S.image fun x => (s.2.tab (.name x)).getD (Classical.arbitrary _)) fun rid hr => ?_).trans card_image_le
  obtain ⟨x, hx, e⟩ := h rid hr
  exact mem_image.2 ⟨x, hx, by rw [e]; rfl⟩

theorem inner_tab (c : Ext G) (s : Vault G × Tape G) : ∀ r ∈ (inner X M true c s).support, Grows s.2.tab r.2.2.tab := fun r hr => by
  obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
  exact lawWith_inv (Inv := fun t : Tape G => Grows s.2.tab t.tab) (fun c t h r hr => h.trans (tape_later c t r hr).tab) _
    (.refl _) y hy

theorem inner_named {S : Finset G.Name} (c : Ext G) (hc : marks false userStarts c = false) (s : Vault G × Tape G) (hs : Named S s) :
    ∀ r ∈ (inner X M true c s).support, Named S r.2 := fun r hr rid h => by
  have g := inner_tab c s r hr
  obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
  obtain ⟨x, hx, e⟩ := hs rid (lawWith_leaves (vault_filed c s.1 hc) s.2 y hy h)
  exact ⟨x, hx, g _ _ e⟩

theorem plays_named {S : Finset G.Name} {α : Type} {p : Plays G α} (hp : p.Calls (marks false userStarts) 0) {s : Vault G × Tape G}
    (hs : Named S s) : ∀ r ∈ (lawWith (inner X M true) p s).support, Named S r.2 := by
  induction p generalizing s with
  | ret a => intro r hr; rwa [mem_lawWith_pure.1 hr]
  | draw l k ih => intro r hr; obtain ⟨b, -, hb⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr; exact ih b (hp b) hs r hb
  | ask c k ih =>
    intro r hr; obtain ⟨y, hy, hb⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
    exact ih y.1 ((hp.2 _).mono (Nat.sub_le _ _)) (inner_named c (by simpa using hp.1) s hs y hy) r hb

theorem user_start (i x priv) (F : G.Func) (T : Tape G) : ∀ y ∈ (lawWith (tape X) (lift (user X (.start i x priv) F)) T).support,
    ∀ rid ∈ filed y.1.2, rid ∈ filed F ∨ y.1.1.isSome ∧ y.2.tab (.name x) = some rid := by
  intro y hy
  simp only [user] at hy
  split at hy
  · obtain rfl := mem_lawWith_pure.1 hy; exact fun _ => .inl
  · split_ifs at hy
    · obtain ⟨a, ha, hy⟩ := (PMF.mem_support_bind_iff _ _ _).1 hy
      obtain rfl := mem_lawWith_pure.1 hy
      have e := (mem_tape_hash ha).1
      dsimp only
      split_ifs with k
      · exact fun rid h => (mem_insert.1 (filed_update rfl h)).symm.imp_right fun h => ⟨rfl, by rw [e, h]; simp⟩
      · exact fun _ => .inl
    · obtain rfl := mem_lawWith_pure.1 hy; exact fun _ => .inl

theorem inner_start {S : Finset G.Name} (i x priv) (s : Vault G × Tape G) (hs : Named S s) :
    ∀ r ∈ (inner X M true (.inl (.inl (.start i x priv))) s).support, Named (if r.1.isSome then insert x S else S) r.2 := by
  intro r hr rid h
  have g := inner_tab _ s r hr
  obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
  obtain ⟨z, hz, rfl⟩ := mem_lawWith_map.1 hy
  obtain ⟨w, hw, rfl⟩ := mem_lawWith_map.1 hz
  rcases user_start i x priv _ _ w hw rid h with k | k
  · obtain ⟨x', hx, e⟩ := hs rid k
    exact ⟨x', by split_ifs; exacts [mem_insert_of_mem hx, hx], g _ _ e⟩
  · exact ⟨x, by rw [if_pos k.1]; exact mem_insert_self _ _, k.2⟩

theorem mid_named (hX : X.Ok M) (c : G.Call) (s : Mid G) (S : Finset G.Name) (hs : Parsed X s.1 ∧ Named S s.2) :
    ∀ r ∈ (mid X M true c s).support, Parsed X r.2.1 ∧ Named (S ∪ (c.taken r.1).toFinset) r.2.2 := fun r hr => by
  obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
  refine ⟨lawWith_leaves (parsed_front₀ c hs.1) s.2 y hy, ?_⟩
  by_cases h : ∃ i x priv, c = .start i x priv
  · obtain ⟨i, x, priv, rfl⟩ := h
    obtain ⟨a, ha, hy⟩ := (PMF.mem_support_bind_iff _ _ _).1 hy
    have k := inner_start i x priv s.2 hs.2 a ha
    rcases a with ⟨_ | ⟨rid, n⟩, t⟩
    · obtain rfl := mem_lawWith_pure.1 hy
      simpa [Call.taken] using k
    · have := (calls_acts (b := false) (u := userStarts) (calls_started (X := X) (M := M) s.1 i n x rid)).map
        (f := fun o => ((some (rid, o.1) : Option (G.Dg × (G.H → G.Mac))), o.2))
      have k := plays_named this k y (by rw [← via_map]; exact hy)
      obtain ⟨w, -, rfl⟩ := mem_lawWith_map.1 (show y ∈ (lawWith _ (_ <$> _) t).support by rw [← via_map]; exact hy)
      simpa [Call.taken, union_comm] using k
  · have z : cost G false userStarts c = 0 := by cases c <;> simp [cost, userStarts] at h ⊢
    have e : c.taken y.1.1 = none := by cases c <;> first | rfl | simp at h
    simpa [e] using plays_named (z ▸ calls_front₀ hX c hs.1) hs.2 y hy

/-! ## The run -/

theorem mid_grows (hX : X.Ok M) {μ : Vault G × Tape G → ℕ} {b : Bool} {u : G.User → Bool}
    (hμ : ∀ c s, ∀ r ∈ (inner X M true c s).support, μ r.2 ≤ μ s + (marks b u c).toNat) (c : G.Call) (s : Mid G)
    (hs : Parsed X s.1) : ∀ r ∈ (mid X M true c s).support, Parsed X r.2.1 ∧ μ r.2.2 ≤ μ s.2 + cost G b u c := fun r hr => by
  obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
  exact ⟨lawWith_leaves (parsed_front₀ c hs) s.2 y hy, grows_one hμ (calls_front₀ hX c hs) s.2 y hy⟩
end Count
open Count

theorem counts (hX : X.Ok M) {α : Type} (A : Prog G.Call (Call.Ans G) α) {N : Counts} (hN : N.Bound A) :
    ∀ r ∈ (runMid X M true A).support,
      r.2.2.2.names + r.2.2.2.chains + r.2.2.2.links + r.2.2.2.coins ≤ N.calls G ∧ r.2.2.2.drawn ≤ N.salts ∧
      #{rid | (r.2.2.1.F.records rid).isSome} ≤ N.names := by
  intro r hr
  obtain ⟨ω, -, hr⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
  obtain ⟨h₁, h₂, h₃, -, h₅⟩ := hN
  refine ⟨?_, ?_, ?_⟩
  · have := grows_two (Inv := fun s : Mid G => Parsed X s.1) (μ := fun s => ticks s.2.2)
      (k := 2 + (Fintype.card G.H + 1) * parts G.deep) (fun c s hs y hy => by
        have := mid_grows hX (μ := fun s => ticks s.2) inner_ticks c s hs y hy
        refine ⟨this.1, this.2.trans (Nat.add_le_add_left ?_ _)⟩
        cases c <;> simp [cost, userStarts]
        omega) h₁ h₂ parsed_first r hr
    exact this.trans (le_of_eq (Nat.zero_add _))
  · have := grows_two (Inv := fun s : Mid G => Parsed X s.1) (μ := fun s => s.2.2.drawn) (k := 0) (fun c s hs y hy => by
        have := mid_grows hX (μ := fun s => s.2.drawn) inner_drawn c s hs y hy
        refine ⟨this.1, this.2.trans (Nat.add_le_add_left ?_ _)⟩
        cases c <;> simp [cost, userDraws]) h₃ h₃ parsed_first r hr
    simpa [Tape.first] using this
  · obtain ⟨T, hT, -, k⟩ := h₅.run (Inv := fun S (s : Mid G) => Parsed X s.1 ∧ Named S s.2) (mid_named hX)
      ⟨parsed_first, fun rid h => by simp [filed, Vault.first] at h⟩ r hr
    exact k.card.trans hT

end SeedEngine.Proof.Game
