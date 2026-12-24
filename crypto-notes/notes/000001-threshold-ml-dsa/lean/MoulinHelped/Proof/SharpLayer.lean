import MoulinHelped.Proof.SharpLevel
import MoulinHelped.Proof.SharpTie
open Common.Hop
noncomputable section
namespace MoulinHelped.Sharp
open Classical Function Shared.Games Moulin.Proof Common Shared.Gauss MoulinHelped.Linking
open MoulinHelped.Linking.Hide (Only)
open MoulinMajority.Linking.Hide (Coup)
variable {G : Setup} {cts : List (Party G × Bytes)}

def Ct := {l : Bytes // l.length ≤ 1568}
instance : Finite Ct := (List.finite_length_le (Fin 256) 1568).to_subtype
instance : Fintype Ct := .ofFinite _
abbrev holds : Ct → Bytes → Prop := fun h y => h.1 ∈ tails y
theorem tails_short {ct y : Bytes} (h : ct ∈ tails y) : ct.length ≤ 1568 := by
  have (l : Bytes) (n : ℕ) : (l.rtake n).length ≤ n := by rw [List.rtake, List.length_drop]; omega
  rcases List.mem_pair.1 h with e | e <;> rw [e] <;> exact this ..
theorem few (y : Bytes) : (Finset.univ.filter (holds · y)).card ≤ 2 :=
  (Finset.card_le_card_of_injOn (t := (tails y).toFinset) (fun h : Ct => h.1) (fun _ m => List.mem_toFinset.2 (Finset.mem_filter.1 m).2)
    fun _ _ _ _ e => Subtype.ext e).trans (List.toFinset_card_le _)
abbrev KReply : Keyed.Call Coins holds → Type := Keyed.Call.Reply (N := Coins) (fun _ : Bytes => Stream) holds
abbrev Kp := Prog (Keyed.Call Coins holds ⊕ (Cell ⊕ Names)) (Two KReply LA)
abbrev Bc := Keyed.Cell Coins Ct Bytes
abbrev BA := Two LA (Keyed.Cell.Ans (N := Coins) (H := Ct) fun _ : Bytes => Stream)
abbrev Bp := Prog ((Cell ⊕ Names) ⊕ Bc) BA
abbrev νL := laws Cell.law Names.law
abbrev νB := laws νL (Keyed.Cell.law (N := Coins) (H := Ct) fun _ : Bytes => unif Stream)
def toCoins (key : Bytes) : Coins := fun i => key.getD i 0
theorem ofFn_toCoins {key : Bytes} (h : key.length = 32) : List.ofFn (toCoins key) = key :=
  List.ext_getElem (by rw [List.length_ofFn, h]) fun i u v => by rw [List.getElem_ofFn, toCoins, List.getD_eq_getElem _ _ v]
def boxed (cts : List (Party G × Bytes)) : (z : Cell ⊕ Names) → Kp (LA z)
  | .inl (.own (κ, c, w, y)) => if h : κ = 0 ∧ Good cts c y then .ask (.inl (.eval ⟨ctAt cts c, tails_short h.2.2⟩ y h.2.2)) .ret
      else .ask (.inr (.inl (.own (κ, c, w, y)))) .ret
  | .inl (.pub (.prf key w y)) => if w = label "pair" ∧ key.length = 32 then .ask (.inl (.ask (toCoins key) y)) .ret
      else .ask (.inr (.inl (.pub (.prf key w y)))) .ret
  | z => .ask (.inr z) .ret
def below (late : Bool) : (y : Keyed.Call Coins holds ⊕ (Cell ⊕ Names)) → Bp (Two KReply LA y)
  | .inl (.ask n x) => .ask (.inr (.base n x)) .ret
  | .inl (.eval h x _) => if late then .ask (.inr (.own h x)) .ret else .ask (.inr (.name h)) fun n => .ask (.inr (.base n x)) .ret
  | .inl (.show _) => .ret (Classical.arbitrary Coins)
  | .inr z => .ask (.inl z) .ret
inductive Spot (cts : List (Party G × Bytes)) : Cell ⊕ Names → (Cell ⊕ Names) ⊕ Bc → Prop
  | side (z) (h : Other z) (g : ∀ (n : Coins) y, z ≠ .inl (.pub (.prf (List.ofFn n) (label "pair") y))) : Spot cts z (.inl z)
  | base (n : Coins) (y) : Spot cts (.inl (.pub (.prf (List.ofFn n) (label "pair") y))) (.inr (.base n y))
  | name (c) (h : Ct) (l : c < cts.length) (e : ctAt cts c = h.1) : Spot cts (.inr (.kem c)) (.inr (.name h))
  | own (c) (h : Ct) (y) (l : c < cts.length) (e : ctAt cts c = h.1) : Spot cts (.inl (.own (0, c, label "pair", y))) (.inr (.own h y))
theorem Spot.grow {z z'} (h : Spot cts z z') (l) : Spot (cts ++ l) z z' := by
  cases h with
  | side z h g => exact .side z h g
  | base n y => exact .base n y
  | name c h u e => exact .name c h (u.trans_le (by simp)) ((ctAt_grow u l).trans e)
  | own c h y u e => exact .own c h y (u.trans_le (by simp)) ((ctAt_grow u l).trans e)
theorem ctAt_iff (d : (cts.map (·.2)).Nodup) {c c'} {h h' : Ct} (l : c < cts.length) (l' : c' < cts.length) (e : ctAt cts c = h.1)
    (e' : ctAt cts c' = h'.1) : c = c' ↔ h = h' := by
  refine ⟨fun u => Subtype.ext (e.symm.trans (u ▸ e')), fun u => ?_⟩
  rw [ctAt, List.getElem?_eq_getElem l] at e; rw [ctAt, List.getElem?_eq_getElem l', ← u, ← e] at e'
  exact (List.Nodup.getElem_inj_iff d (i := c) (j := c') (hi := by simpa) (hj := by simpa)).1 (by simpa using e'.symm)
theorem fits (d : (cts.map (·.2)).Nodup) : Fits νL νB (Spot cts) where
  law z z' s := by cases s <;> exact ⟨rfl, PMF.map_id _⟩
  one z z' w w' s t := by
    cases s with
    | side z h g =>
      cases t with
      | side => simp
      | base n y => simpa using g n y
      | name => simpa using fun e : z = _ => by subst e; exact h
      | own => simpa using fun e : z = _ => by subst e; exact h rfl
    | base n y =>
      cases t with
      | side z h g => simpa using (g n y).symm
      | base => simp only [Sum.inl.injEq, Sum.inr.injEq, Cell.pub.injEq, Fun.prf.injEq, Keyed.Cell.base.injEq,
          List.ofFn_injective.eq_iff, true_and]
      | _ => simp
    | name c h l e =>
      cases t with
      | side _ h g => exact iff_of_false (fun e => by subst e; exact h) nofun
      | name c' h' l' e' => simp [ctAt_iff d l l' e e']
      | _ => simp
    | own c h y l e =>
      cases t with
      | side _ h g => exact iff_of_false (fun e => by subst e; exact h rfl) nofun
      | own c' h' y' l' e' => simp [ctAt_iff d l l' e e']
      | _ => simp
theorem par_other (late : Bool) {z} (h : Other z) : Par (Spot cts) (call z : Lv _) ((boxed cts z).via (below late)) := by
  have side (z) (h : Other z) (g) : Par (Spot cts) (call z : Lv _) ((.ask (.inr z) .ret : Kp _).via (below late)) :=
    .ask (Spot.side z h g) rfl fun _ => .ret _
  rcases z with ((_ | _ | ⟨key, w, y⟩) | ⟨κ, c, w, y⟩ | _ | _) | _ | c | _ <;> try exact side _ h nofun
  · rw [boxed]; split_ifs with u
    · obtain ⟨rfl, u⟩ := u
      have := Spot.base (cts := cts) (toCoins key) y
      rw [ofFn_toCoins u] at this
      exact .ask this rfl fun _ => .ret _
    · exact side _ h fun n y e => u (by cases e; exact ⟨rfl, List.length_ofFn⟩)
  · rw [boxed, dif_neg fun u => h u.1]; exact side _ h nofun
theorem sound_cases {z} (h : Sound cts z) : Other z ∨ ∃ c y, z = .inl (.own (0, c, label "pair", y)) ∧ Good cts c y := by
  rcases z with (_ | ⟨κ, c, w, y⟩ | _ | _) | _ | _ | _ <;> try exact .inl h
  by_cases e : κ = 0
  · obtain ⟨rfl, g⟩ := h e; exact .inr ⟨c, y, by rw [e], g⟩
  · exact .inl e
theorem par_soon (z) (h : Sound cts z) : Par (Spot cts) (opened z) ((boxed cts z).via (below false)) := by
  rcases sound_cases h with o | ⟨c, y, rfl, g⟩
  · rw [o.opened]; exact par_other false o
  · rw [opened, if_pos rfl, boxed, dif_pos ⟨rfl, g⟩]
    exact .ask (Spot.name c ⟨_, tails_short g.2⟩ g.1 rfl) rfl fun v => .ask (Spot.base v y) rfl fun _ => .ret _
theorem par_later (z) (h : Sound cts z) : Par (Spot cts) (call z : Lv _) ((boxed cts z).via (below true)) := by
  rcases sound_cases h with o | ⟨c, y, rfl, g⟩
  · exact par_other true o
  · rw [boxed, dif_pos ⟨rfl, g⟩]
    exact .ask (Spot.own c ⟨_, tails_short g.2⟩ y g.1 rfl) rfl fun _ => .ret _
variable (k : Kit G)
def apart (b : Bool) (s : HiddenStore G × Log) : Bool := Log.verdict b s && decide (Shut.Spread s.1)
def layer : Layer (Party G → Bytes) (SecretCall.Reply (G := G)) Bool Unit KReply Bool where
  σ := HiddenStore G × Log
  Z := Cell ⊕ Names
  V := LA
  ν := νL
  first _ := begin k
  host x s := (noted k (level k 2) x s).via (boxed s.1.cts)
  last b s := pure (apart b s)
theorem boxed_one (c) (z : Cell ⊕ Names) : Law.Calls c (boxed cts z) 1 := by
  rcases z with ((_ | _ | ⟨key, w, y⟩) | ⟨κ, c, w, y⟩ | _ | _) | _ | c | _ <;> try exact calls_one _
  all_goals rw [boxed]; split_ifs <;> exact calls_one _
theorem steps (c) : (layer k).Steps Sec.isOra (onBelow c) (fun _ => True) 32 :=
  ⟨fun _ => spends_of (P := fun _ => True) (fun _ _ => trivial) (leaves_true _), fun x σ _ _ => spends_of (P := fun _ => True)
    (calls_via (k := 1) ((pal_level σ.1 k [] x).map _).calls fun z => boxed_one _ z) (leaves_true _), fun _ _ _ => trivial⟩
theorem profile (o : Keyed.Call Coins holds → Bool) (ho : ∀ n x, o (.ask n x)) : (layer k).Profile Sec.isOra o fun n => max n 1 := by
  rintro (f | _) σ h <;> try cases h
  obtain ⟨z, m, a, e⟩ := ask_cell σ.1 f
  refine ⟨m <$> boxed σ.1.cts (.inl z), ?_, fun n => weigh_map _ ?_⟩
  · show (noted k (level k 2) (.ask f) σ).via (boxed σ.1.cts) = _
    unfold noted
    rw [show level k 2 σ.1 (.ask f) = (·, σ.1) <$> m <$> call (Sum.inl z) from level_ask σ.1 k 2 e]
    simp only [Hop.via_map, via_call, Functor.map_map]
    exact (Functor.map_map m (·, σ) _).symm
  · rcases z with (_ | _ | ⟨key, w, y⟩) | ⟨κ, c, w, y⟩ | _ | _ <;> try exact ⟨le_max_right .., fun _ => trivial⟩
    · rw [boxed]; split_ifs
      exacts [⟨ho .., le_max_left .., fun _ => trivial⟩, ⟨le_max_right .., fun _ => trivial⟩]
    · rw [boxed, dif_neg fun u => a u.1]; exact ⟨le_max_right .., fun _ => trivial⟩
end MoulinHelped.Sharp
