import MoulinMajority.Sealed.Adaptive.Moves.Proof.TablesKeeps
/-! # What the code costs, and the hashes that standing parties are given do not collide -/
noncomputable section
namespace MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Veiled
open Common hiding put put_self put_ne
open Classical Function Common.Threshold Common.Hop MoulinMajority.Linking.Guess
open MoulinMajority.Adaptive.Sessions hiding Room Given
open MoulinMajority.Sessions (Upto)
open MoulinMajority.Sealed (own_of_cost weighs_of Weighs)
open MoulinMajority.Linking.Name (rest rest_ret rest_draw rest_ask)
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open scoped ENNReal
variable {G : Setup} {α β : Type} {W : Gear G} {M : ℕ} {s : Trunk G}
set_option exponentiation.threshold 600

/-! ## One read for a call of the adversary -/
def Single : Atom G → Prop | .value _ | .use .. => False | _ => True
/-- The code makes one read, which is not under a name. -/
def Once (p : Atoms G β) : Prop := ∃ a, Single a ∧ ∃ f : a.Ans → β, p = .ask a fun y => .ret (f y)
theorem Once.ask (a : Atom G) (h : Single a) (f : a.Ans → β) : Once (.ask a fun y => .ret (f y)) := ⟨a, h, f, rfl⟩
theorem once_owned (o p) (u : Use G) : Once (owned extra o p u) := by rcases u with (_ | _ | _) | _ <;> exact .ask _ (by exact trivial) id
theorem once_lock (k : Vault G) (y u) : Once (lock k y u) := by
  rw [lock]; cases Vault.spare k y
  exacts [⟨.keyed y u, trivial, id, rfl⟩, once_owned ..]
theorem once_pub (k : Vault G) (y : Spot G) : Once (pub k y) :=
  ask_both k (rd := cell) (rest := passed k) (rd' := cell) (rest' := passed k) (fun _ p _ => Once p) y (fun c _ => ⟨.cell c, trivial, id, rfl⟩)
    (by cases y <;> first | exact once_lock _ _ (.keyed _) | exact .ask _ (by exact trivial) id)
theorem once_more (k : Vault G) (y : More G) : Once (more k y) := by
  cases y with
  | half k y => exact ⟨.half k y, trivial, id, rfl⟩
  | pad y rid n => exact once_lock k y (.pad rid n)
  | coins y t i j =>
    rw [more]; cases k.draws.find? _
    · exact .ask _ (by exact trivial) id
    · dsimp only [Option.elim]; split <;> exact .ask _ (by exact trivial) id
  | _ => exact .ask _ (by exact trivial) id
theorem host_once {Z A : Type} {V : Z → Type} (c : Way G V A) {x : Svc G} (o : x.marked) (a : A) (e : c.pre x s a = pure a) :
    ∃ y, Single y ∧ ∃ f : y.Ans → x.Ans, c.host W x (s, a) = (·, (s, a)) <$> f <$> c.run s a y := by
  have one (p : Atoms G x.Ans) (e' : code W x s = (·, s) <$> p) (h : Once p) :
      ∃ y, Single y ∧ ∃ f : y.Ans → x.Ans, c.host W x (s, a) = (·, (s, a)) <$> f <$> c.run s a y := by
    obtain ⟨y, u, f, rfl⟩ := h
    exact ⟨y, u, f, by rw [Way.host, e, pure_bind, e', Hop.via_map, Functor.map_map]; rfl⟩
  cases x with
  | ora z => exact one (atom (.ora z)) rfl ⟨.ora z, trivial, id, rfl⟩
  | ask y => exact one _ rfl (once_pub _ y)
  | more y => exact one _ rfl (once_more _ y)
  | _ => cases o
theorem weigh_map {Q Z : Type} {R : Q → Type} {V : Z → Type} {o : Q → Bool} {k : ℕ} (f : α → β) {p : Prog (Q ⊕ Z) (Two R V) α} :
    ∀ {n}, Weigh o k p n → Weigh o k (f <$> p) n := by
  induction p with
  | ret => exact id
  | draw => exact id
  | ask x _ ih => cases x; exacts [fun h => ⟨h.1, h.2.1, fun r => ih r (h.2.2 r)⟩, fun h => ⟨h.1, fun r => ih r (h.2 r)⟩]

/-! ## The calls under keys and the hashes that honest code makes -/
def heavy : Atom G → Bool | .keyed .. | .cell (.base (.hash _)) | .extra (.base (.context ..)) => true | _ => false
def wide : Svc G → Bool := fun | .wish _ (.old _ (.close _ _ S ..)) | .wish _ (.old _ (.due _ S _)) => 256 < S.card | _ => false
def cost : Svc G → ℕ | .wish _ (.old _ (.ora _)) => 0 | .wish .. => 512 | _ => 0
theorem Once.upto {p : Atoms G β} (h : Once p) : Upto heavy p 1 := by obtain ⟨a, -, f, rfl⟩ := h; exact .ask _ f (Bool.toNat_le _)
theorem upto_key (i j o) (u : Use G) : Upto heavy (key W s i j o u) 1 := by
  rw [key]; cases s.found W i j o with
  | none => exact (once_owned ..).upto
  | some z =>
    dsimp only [Option.elim]; split
    exacts [.ask _ id (Bool.toNat_le _), Upto.then (.ask _ id le_rfl) fun y => (once_lock _ y u).upto]
theorem code_cost (x : Svc G) (o : ¬ x.marked) (nb : ¬ wide x) : Upto heavy (code W x s) (cost x) := by
  cases x with
  | ora | ask | more => exact absurd rfl o
  | side => exact .ask _ _ le_rfl
  | pk => exact .ret _
  | fall j =>
    rw [code]; split
    · exact .ret _
    · exact .map _ (Upto.then (Upto.mapM (n := 0) (fun _ => by exact ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩) _) fun _ => .ret _)
  | wish i y =>
    rw [code]; split
    · exact .ret _
    have few {S : Finset (Party G)} (h : S.card ≤ 256) (κ : Ring G) (l v) (f : Party G → Labels G) :
        Upto heavy ((others S i).mapM fun j => key W s i j (κ j) (.keyed (.mark l (f j) v))) 256 :=
      (Upto.mapM (fun j => upto_key (W := W) (s := s) i j (κ j) (.keyed (.mark l (f j) v))) (others S i)).mono
        ((mul_one _).trans_le ((Finset.length_sort _).trans_le (Finset.card_erase_le.trans h)))
    have up {γ : Type} {p : Atoms G γ} (h : Upto heavy p 1) : Upto heavy p 512 := h.mono (by norm_num)
    cases y with
    | cts | context => exact up (.ask _ _ le_rfl)
    | send u t j =>
      rw [wishing, Chest.send]; cases s.sends.lookup (i, u, t, j)
      exacts [.ask _ _ (Nat.zero_le _), .ret _]
    | flow j h rid out R =>
      exact ((upto_key i j h (.keyed (.run ..))).bind fun _ => (once_pub _ (.streams ..)).upto.bind fun _ => .map _ (upto_key i j h (.pad ..))).mono
        (show 1 + (1 + 1) ≤ 512 by norm_num)
    | wide => exact ⟨Nat.zero_le _, fun _ => ⟨Nat.zero_le _, fun _ => ⟨Nat.zero_le _, fun _ => trivial⟩⟩⟩
    | old κ y =>
      refine .map _ ?_
      cases y with
      | ora => exact .ask _ id le_rfl
      | nonce | seeds => exact .ask _ id (Nat.zero_le _)
      | hash x => exact up (once_pub _ (.hash x.raw)).upto
      | pub => exact .map _ (up (once_pub ..).upto)
      | runKey j rid => exact up (upto_key i j _ (.keyed (.run ..)))
      | tag j => exact up (upto_key i j _ (.keyed (.echo ..)))
      | check j => exact .map _ (up (upto_key i j _ (.keyed (.echo ..))))
      | expects v j => exact .map _ (up (upto_key i j _ (.keyed (.mark ..))))
      | due v S => exact .map _ ((few (by simpa [wide] using nb) κ .view v fun j => nums (κ j) κ.new j i).mono (show 256 ≤ 512 by norm_num))
      | close l v S last b =>
        have h : S.card ≤ 256 := by simpa [wide] using nb
        refine (few h κ l v fun j => nums (κ j) κ.new i j).bind (m := 256) fun _ => (few h κ l v fun j => nums (κ j) κ.new j i).bind (m := 0) fun _ => ?_
        cases last
        · exact .ask _ _ le_rfl
        · exact Upto.then (Upto.mapM (n := 0) (fun y : Party G × Mark => Upto.ask (Atom.cell (.base (.markHash v (number κ.new y.1) (number κ.new i) y.2))) id le_rfl) _)
            fun _ => .ask _ _ le_rfl
variable {B : Caller (Svc.Ans (G := G))} {v : Gains}
theorem weighs_cost (t : Tame B M) : Weighs cost (B ()) (0 + 512 * ((6 * G.n + 2 ^ 10) * M) + 0 * 0) :=
  weighs_of (bad := wide) (fun x _ => by
    rcases x with _ | _ | _ | _ | _ | _ | ⟨_, ⟨_, x⟩ | _ | _ | _ | _ | _⟩
    rotate_left 6
    · cases x <;> simp [cost]
    all_goals simp [cost]) _ _ _ _ (calls_none _) t.wishes (calls_none _) t.narrow
theorem calls_room : 0 + 512 * ((6 * G.n + 2 ^ 10) * M) + 0 * 0 ≤ inside G M := by unfold inside; nlinarith [Nat.zero_le (G.n * M), Nat.zero_le G.n]

/-! ## The log of hashes -/
namespace Tidying
abbrev At (G : Setup) := (Cell G ⊕ Extra G) ⊕ Ora
def watched : At G → Bool | .inl (.inl (.base (.hash _))) | .inl (.inr (.base (.context ..))) => true | _ => false
def valueAt : (z : At G) → Below G z → Dig | .inl (.inl (.base (.hash _))), y => y | .inl (.inr (.base (.context ..))), y => y | _, _ => 0
/-- The point z gives the hash of a committee, or of a task between two committees. -/
def Names (z : At G) (ρ ρ' : ℕ) : Prop := z = .inl (.inl (.base (.hash (cohort (G := G) ρ).raw))) ∧ ρ' = ρ ∨ ∃ parts, z = .inl (.inr (.base (.context parts ρ ρ')))
theorem Names.unique {z : At G} {a b a' b'} (h : Names z a b) (h' : Names z a' b') : a = a' ∧ b = b' := by
  obtain ⟨rfl, rfl⟩ | ⟨_, rfl⟩ := h <;> obtain ⟨e, rfl⟩ | ⟨_, e⟩ := h'
  · have : b = b' := by simpa [cohort, Hashed.raw] using e
    exact ⟨this, this⟩
  · cases e
  · cases e
  · cases e; exact ⟨rfl, rfl⟩
def Noted (s : Trunk G × Shown G) (L : Hop.Seen (Below G)) : Prop := ∀ x ∈ s.1.log, ∃ b ∈ L, Names b.1 x.old x.new ∧ valueAt b.1 b.2 = x.cx
theorem kept {P : α → Prop} {p : Low G α} (h : Leaves P p) (L : Hop.Seen (Below G)) : Leaves (fun r => P r.1 ∧ L ⊆ r.2) (p.serve (logger watched) L) := by
  induction p generalizing L with
  | ret a => exact ⟨h, fun _ => id⟩
  | draw q k ih => exact fun b => ih b (h b) L
  | ask z k ih =>
    refine fun y => leaves_imp (ih y (h y) _) fun r u => ⟨u.1, List.Subset.trans ?_ u.2⟩
    dsimp only; split
    exacts [List.subset_cons_self .., fun _ => id]
theorem pre_plain (x : Svc G) (s : Trunk G) (a) : (plain false).pre x s a = pure a := by cases x <;> rfl
theorem log_of {x : Svc G} {r} (h : Ends W s x r) (a : ∀ i κ y, x = .wish i (.old κ (.hash y)) → Refused s.vault i (.old κ (.hash y)))
    (b : ∀ i p ρ ρ', x = .wish i (.context p ρ ρ') → Refused s.vault i (.context p ρ ρ')) : r.2.log = s.log := by
  cases x with
  | ora | side | ask | more | pk => exact congrArg Trunk.log h
  | fall j =>
    by_cases f : j ∈ s.vault.fallen
    · exact congrArg Trunk.log ((if_pos f).mp h)
    · obtain ⟨l, -, e⟩ := (if_neg f).mp h; rw [e]; rfl
  | wish i x =>
    by_cases f : Refused s.vault i x
    · exact congrArg Trunk.log ((if_pos f).mp h)
    replace h := (if_neg f).mp h
    cases x with
    | cts | wide => exact congrArg Trunk.log h
    | flow => rw [show r.2 = _ from h]; rfl
    | context => exact (f (b _ _ _ _ rfl)).elim
    | send =>
      rcases h with h | ⟨k, b, e⟩
      · exact congrArg Trunk.log h.2
      · rw [e, posted]; split <;> rfl
    | old κ x =>
      cases x with
      | hash => exact (f (a _ _ _ rfl)).elim
      | _ => rw [show r.2 = _ from h]; rfl
theorem noted (x : Svc G) (s : Trunk G × Shown G) (L) (u : Noted s L) : Leaves (fun r => Noted r.1.2 r.2) (((plain false).host W x s).serve (logger watched) L) := by
  obtain ⟨s, a⟩ := s
  rw [Way.host, pre_plain, pure_bind]
  by_cases h : ∃ i κ y, x = .wish i (.old κ (.hash y)) ∧ ¬ Refused s.vault i (.old κ (.hash y))
  · obtain ⟨i, κ, y, rfl, f⟩ := h
    rw [code, if_neg f]
    refine fun w z m => (List.mem_append.1 m).elim (fun m => ⟨_, .head _, ?_⟩) fun m => let ⟨b, mb, v⟩ := u z m; ⟨b, .tail _ mb, v⟩
    rw [madeOf, hashed] at m; split at m
    · next e => cases List.mem_singleton.1 m; exact ⟨.inl ⟨by rw [← e.choose_spec], rfl⟩, rfl⟩
    · cases m
  by_cases h' : ∃ i p ρ ρ', x = .wish i (.context p ρ ρ') ∧ ¬ Refused s.vault i (.context p ρ ρ')
  · obtain ⟨i, p, ρ, ρ', rfl, f⟩ := h'
    rw [code, if_neg f]
    exact fun w z m => (List.mem_cons.1 m).elim (fun e => ⟨_, .head _, by rw [e]; exact ⟨.inr ⟨p, rfl⟩, rfl⟩⟩) fun m => let ⟨b, mb, v⟩ := u z m; ⟨b, .tail _ mb, v⟩
  refine leaves_imp (kept (P := fun r : x.Ans × Trunk G × Shown G => r.2.1.log = s.log) (leaves_bind (leaves_via (ends W s x) _) fun r e => by
    exact log_of e (fun i κ y w => by_contra fun f => h ⟨i, κ, y, w, f⟩) fun i p ρ ρ' w => by_contra fun f => h' ⟨i, p, ρ, ρ', w, f⟩) L) fun r e z m => ?_
  obtain ⟨b, mb, v⟩ := u z (e.1 ▸ m)
  exact ⟨b, e.2 mb, v⟩
/-- The program is one call. -/
def Lone (p : Low G β) : Prop := ∃ z, ∃ f : Below G z → β, p = .ask z fun y => .ret (f y)
theorem Lone.ask (z) (f : Below G z → β) : Lone (.ask z fun y => .ret (f y)) := ⟨z, f, rfl⟩
theorem lone_read (x) : Lone (Chest.read (G := G) peek x) := by obtain ⟨_ | _, _⟩ := x <;> exact .ask _ id
theorem lone_run (a : Shown G) {y : Atom G} (h : Single y) : Lone ((plain false).run s a y) := by
  cases y with
  | ora | cell | extra => exact .ask _ id
  | half => exact lone_read _
  | keyed y u =>
    show Lone (Option.elim (a.find? _) _ _)
    cases a.find? _ <;> rcases u with (_ | _ | _) | _ <;> exact .ask _ id
  | value | use => cases h
theorem upto_read (x) : Upto watched (Chest.read (G := G) peek x) 0 := by obtain ⟨_ | _, _⟩ := x <;> exact .ask _ id le_rfl
theorem upto_value (z : Named G) : Upto watched (Chest.value peek z) 0 := (upto_read _).then fun _ => (upto_read _).then fun _ => .ret _
theorem upto_under {A : Type} (o : Option A) (y) (u : Use G) (f : A → Option (Handle G)) (g : A → Party G × Party G) :
    Upto watched (o.elim (based look peek y u) fun z => owned peek (f z) (g z) u) 0 := by
  cases o <;> rcases u with (_ | _ | _) | _ <;> exact .ask _ id le_rfl
theorem upto_run (a : Shown G) (y : Atom G) : Upto watched ((plain false).run s a y) (heavy y).toNat := by
  cases y with
  | ora => exact .ask _ id le_rfl
  | cell c => exact .ask _ id (by cases c <;> first | exact le_rfl | (rename_i x; cases x <;> exact le_rfl))
  | extra c => exact .ask _ id (by cases c <;> first | exact le_rfl | (rename_i x; cases x <;> exact le_rfl))
  | half => exact upto_read _
  | value => exact upto_value _
  | keyed y u => exact (upto_under _ y u _ _).mono (Nat.zero_le _)
  | use z u => exact (upto_value z).then fun y => upto_under _ y u (fun _ => none) id
theorem upto_host (x : Svc G) (s : Trunk G × Shown G) (o : ¬ x.marked) (nb : ¬ wide x) : Upto watched ((plain false).host W x s) (cost x) := by
  rw [Way.host, pre_plain, pure_bind]
  exact .map _ ((code_cost x o nb).via (upto_run s.2))
def drawn (G : Setup) : Low G (Unit × Trunk G × Shown G) := .draw (unif (Keys G)) fun k => .draw (unif (Party G → Dig)) fun x => .ret ((), first k x, [])
theorem game_eq (l : Bool → Trunk G × Shown G → Bool) : ENNReal.ofReal ((Game.on (belowLaw G) (drawn G) ((plain false).host W) fun b s => pure (l b s)).chance B) =
    (plain false).worth W (belowLaw G) l [] B := by
  rw [chance_on, ENNReal.ofReal_toReal (PMF.apply_ne_top _ _)]
  exact (lazy_drawn ..).trans (congrArg _ (funext fun k => (lazy_drawn ..).trans (congrArg _ (funext fun x => rfl))))
theorem mass (d : Dig) : (unif Dig).toOuterMeasure {y | y = d} ≤ .ofReal (1 / 2 ^ 512) := by
  rw [show {y | y = d} = {d} from rfl, PMF.toOuterMeasure_apply_singleton, unif, PMF.uniformOfFintype_apply, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_fin, one_div, ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_pow (by norm_num)]
  refine le_of_eq (congrArg _ ?_)
  rw [show (256 : ℕ) = 2 ^ 8 by norm_num, ← pow_mul, Nat.cast_pow, ENNReal.ofReal_ofNat]; rfl
theorem collide_chance (W : Gear G) (mono : Mono v) (hv : v.Bounds Svc.marked B) (t : Tame B M) :
    (Game.on (belowLaw G) (drawn G) ((plain false).host W) fun _ s => pure (!decide (Tidy s.1.log))).chance B ≤ v.collide 1 (inside G M) (1 / 2 ^ 512) := by
  refine (collide_le (belowLaw G) (drawn G) ((plain false).host W) B watched Svc.marked (fun _ s => pure (!decide (Tidy s.1.log))) valueAt Noted
    (fun _ _ _ m => nomatch m) (fun x s L o u => ?_) (fun x s L _ u => noted x s L u) (fun b s L u e A => ?_) v 1 _ (1 / 2 ^ 512) (by positivity)
    (fun x s o => ?_) hv (fun z z' y w _ _ => ?_) (own_of_cost _ Svc.marked _ cost wide (fun _ => by exact ⟨fun _ _ _ _ => trivial⟩) (fun x s o nb => ?_) (fun _ _ => by exact .ret _) B _
      (fun _ => weighs_cost t) fun _ => t.narrow)).trans (mono.collide _ _ _ calls_room (by positivity))
  · obtain ⟨y, -, f, e⟩ := host_once (W := W) (plain false) o s.2 (pre_plain ..)
    exact (show _ = _ from e) ▸ leaves_map _ fun _ => u
  · refine (show ¬ Tidy s.1.log from by simpa using e) fun a ma b mb ab => ?_
    obtain ⟨y, my, e₁, e₂⟩ := u a ma; obtain ⟨y', my', e₃, e₄⟩ := u b mb
    obtain ⟨p, q⟩ := e₁.unique (A y my y' my' (e₂.trans (ab.trans e₄.symm)) ▸ e₃)
    cases a; cases b; cases ab; cases p; cases q; rfl
  · obtain ⟨y, w, f, e⟩ := host_once (W := W) (plain false) o s.2 (pre_plain ..)
    obtain ⟨z, g, e'⟩ := lone_run (s := s.1) s.2 w
    rw [e'] at e
    exact ⟨.ask (.inr z) fun r => .ret (f (g r)), congrArg lower e, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩
  · rcases z with (c | c) | z
    · cases c with
      | base x =>
        cases x with
        | hash => exact mass _
        | _ => cases w
      | _ => cases w
    · cases c with
      | base x =>
        cases x with
        | context => exact mass _
        | _ => cases w
      | _ => cases w
    · cases w
  · exact Upto.via (upto_host x s o nb) fun z => .ask (Sum.inr z) id le_rfl
theorem rest_split {Q Z σ : Type} {R : Q → Type} {V : Z → Type} {ν : (z : Z) → PMF (V z)} {h : (x : Q) → σ → Prog Z V (R x × σ)} {l l₁ l₂ : α → σ → Bool}
    (u : ∀ a s, l a s → l₁ a s ∨ l₂ a s) (p : Prog Q R α) : ∀ s T, rest ν h l p s T ≤ rest ν h l₁ p s T + rest ν h l₂ p s T := by
  induction p with
  | ret a =>
    intro s T; simp only [rest_ret]; have := u a s
    cases e : l a s <;> cases e₁ : l₁ a s <;> cases e₂ : l₂ a s <;> simp_all [indB]
  | draw q k ih => intro s T; simp only [rest_draw, ← avg_sum]; exact avg_le_avg fun b _ => ih b s T
  | ask x k ih => intro s T; simp only [rest_ask, ← avg_sum]; exact avg_le_avg fun y _ => ih _ _ _
end Tidying
theorem tidied : Tidied := fun G W B v M mono hv t => by
  refine le_trans ?_ (add_le_add le_rfl ((Tidying.game_eq fun _ s => !decide (Tidy s.1.log)).ge.trans (ENNReal.ofReal_le_ofReal (Tidying.collide_chance W mono hv t))))
  simp only [Way.worth, starts, ← avg_sum]
  refine avg_le_avg fun k _ => avg_le_avg fun x _ => Tidying.rest_split (fun b s h => ?_) _ _ _
  by_cases c : Tidy s.1.log <;> simp_all [calm, verdict, Sound]
end MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Veiled
