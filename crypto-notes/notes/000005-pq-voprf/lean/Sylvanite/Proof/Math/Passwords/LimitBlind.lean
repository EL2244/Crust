import Sylvanite.Proof.Math.Passwords.LimitCap
import Sylvanite.Proof.Math.Passwords.LimitRaid
import Sylvanite.Spec.Passwords.LimitBlind
/-! The claims against a malicious service, behind the ledgers. -/
namespace Sylvanite.Pw.Harden
open Final Limit Sylvanite.Comp
variable {K St SK : Type} (shape : Bytes → Option Shape) {r : Rate} (u : ℕ) {t₀ t₁ : ℕ}

def Back.known (s : Back K St) : Known := ⟨s.shop.open, s.jobs, s.opened, s.stored.map (·.2), s.unknown⟩

/-- First steps read no response, and the adversary can follow the books. -/
theorem back_calm (b) : ∀ (q : Blind) (_ : ∀ j x, q ≠ .finish j x) (s : Back K St),
    Deaf (fun o => o.2.known = s.known.note q o.1) (Back.step (SK := SK) shape b q s)
  | .load .., _, s => ((Deaf.ask _).map (Q := fun o => o.2.open = s.shop.open) fun _ _ => rfl).map fun _ e => by
    simp only [Back.known, Known.note, Prod.map, e]
  | .enrol .., _, s => by
    simp only [Back.step, Known.note]; split
    · exact rfl
    · exact (enrol_calm ..).map fun _ e => by simp only [Back.known, Known.begin, e]
  | .verify _ (.inl i) _, _, s => by
    simp only [Back.step, Known.note, Back.known, List.getElem?_map]
    rcases s.stored[i]? with _ | ⟨x, a, e⟩
    · exact rfl
    simp only [Option.map_some, Option.elim_some]; split
    · exact rfl
    · exact (verify_calm ..).map fun _ e => by simp only [Known.begin, e]
  | .verify _ (.inr a) _, _, s => by
    simp only [Back.step, Known.note, Back.known]; split <;> rename_i h
    · exact (if_pos h).symm
    · exact (verify_calm ..).map fun _ e => Eq.trans (by simp only [Known.begin, e]) (if_neg h).symm
  | .rekey _ i, _, s => by
    simp only [Back.step, Known.note, Back.known]
    rcases s.opened[i]? with _ | v
    · exact rfl
    · exact (rekey_calm ..).map fun _ e => by simp only [Known.begin, e, Option.elim_some]
  | .finish .., h, _ => (h _ _ rfl).elim

theorem blindFront_cost {v : Blind → ℕ} (q s) : ((blindFront r u t₀ t₁).step q s).Cost v (v q.1) := by
  obtain ⟨q, l, now⟩ := q; obtain ⟨w, L⟩ := s
  cases q <;> simp only [blindFront] <;> (try split) <;> first | exact .pure .. | exact (Cost.ask _).map _

theorem blindFront_light : (blindFront r u t₀ t₁).Light Blind.weights (Blind.weights.timed u t₀ t₁) :=
  ⟨rfl, rfl, rfl, rfl, rfl, fun _ _ => ⟨blindFront_cost .., blindFront_cost .., blindFront_cost .., blindFront_cost ..⟩⟩

theorem blind_step (W : Window (r, r) t₀ t₁) (b q m) (s : (blindFront r u t₀ t₁).ω × (oblivious shape b).σ ℕ ℕ ℕ)
    (e : rooms r t₀ t₁ 1 s.1.2 ≤ m) : (((oblivious shape b).through (blindFront r u t₀ t₁)).step q s).Spends missed
      (fun o m' => rooms r t₀ t₁ 1 o.2.1.2 ≤ m') m := by
  obtain ⟨q, l, now⟩ := q; obtain ⟨⟨w, L⟩, s⟩ := s
  refine Spends.map (Φ := fun o m' => rooms r t₀ t₁ 1 o.1.2.2 ≤ m') ?_ fun _ _ => id
  cases q <;> simp only [blindFront]
  case finish j resp =>
    split
    · exact e
    · exact e
    rename_i hr
    rw [sim_map, sim_ask]
    refine (spends_guarded W hr e (b := fun o : Except Err Unit × _ => bad o.1) fun k => ?_).map fun _ _ y => y.1
    simp only [oblivious, Back.step, Shop.step]
    refine Spends.map (Φ := fun o m' => k + 1 ≤ m' + (bad o.1).toNat) ?_ fun o _ h => by rwa [bad_map]
    split
    · exact Nat.le_add_right ..
    · exact (once_enrolled _ _ _ k).map fun _ _ => id
    · exact (once_verified _ _ _ k).map fun o _ h => by rcases o with (_|_|_|_|_|_|_|_) | _ <;> exact h
  all_goals
    rw [sim_map, sim_ask]
    exact ((back_calm shape b _ (by simp) s).spends m).map fun _ _ y => y.1 ▸ e

variable (W : Window (r, r) t₀ t₁)
def oblivious_sparing (b) : ((oblivious shape b).through (blindFront r u t₀ t₁)).Sparing (units 1 r u t₀ t₁) where
  J m s := rooms r t₀ t₁ 1 s.1.2 ≤ m
  init := fun _ => ⟨Nat.zero_le _, (rooms_init ..).le⟩
  tick _ _ _ e := e
  step := blind_step shape u W b
def unveiled_sparing (d b) : ((unveiled shape d b).through (blindFront r u t₀ t₁)).Sparing (units 1 r u t₀ t₁) where
  J m s := rooms r t₀ t₁ 1 s.1.2 ≤ m
  init := (rooms_init ..).le
  tick _ _ _ e := e
  step := blind_step shape u W b

variable {shape u} {Leak : Type} {M : Model Bytes H} {hard} {Γ : Played M Leak} {o' o : Oprf M Leak} {work δ}
include W in
theorem blinded_of (h : o'.Caps hard o (units 1 r u t₀ t₁)) (c : Oblivious Γ shape o' work fun _ => δ)
    (c' : Unveiled Γ shape o' work δ) (c'' : Binding Γ shape work fun _ => δ) : Blinded r u t₀ t₁ Γ shape o work δ where
  oblivious _ b T z := (c _ b T (h.covers (blindFront_light u) z)).trans_eq
    (by rw [h.at' (oblivious_sparing shape u W false), h.at' (oblivious_sparing shape u W true)])
  unveiled d _ b T x z y := (c' d _ b T x (h.covers (blindFront_light u) z) (Front.cost (blindFront_cost u) y)).trans_eq
    (by rw [h.at' (unveiled_sparing shape u W d false), h.at' (unveiled_sparing shape u W d true)])
  binding _ b z := c'' _ b (rogueFront_bounds u z)

end Sylvanite.Pw.Harden
