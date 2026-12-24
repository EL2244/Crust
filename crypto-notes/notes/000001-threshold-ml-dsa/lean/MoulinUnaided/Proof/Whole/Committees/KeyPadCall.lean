import MoulinUnaided.Proof.Whole.Committees.KeyPadBase
open _root_.Common Common.Coin Shared.Circuit Moulin.Base Moulin.Engine
noncomputable section
namespace MoulinUnaided.Whole.Pairwise.OnHosts.Pads
open Classical Finset Function
open scoped ENNReal
variable {G : Setup} {T : Kinds} {α β γ : Type} {N : Hosts G} {I₀ Q₀ : Type} {R₀ : Q₀ → Type} {B : Net G T I₀ R₀} [Under B]
variable {H : Bytes → Out} {K : Kem} {f : Prf G T} {sk : Host N → Bytes} {tab : Slot N → Bytes}

theorem lawM_lazily {X : Type} {V : X → Type} [∀ x, Fintype (V x)] [∀ x, Nonempty (V x)] (x : X) (F : (x : X) → Option (V x)) :
    distM H (lazily x F) = (F x).elim ((Common.unif (V x)).map fun v => (v, update F x (some v))) fun v => .pure (v, F) := by
  unfold lazily; cases F x with
  | some v => rfl
  | none => simp only [Option.elim, lawM_map, lawM_unif]
theorem random_couple (y : Ora N T) (hy : ¬ Watched y) {F F' : Table N T} (h : ∀ y, ¬ Watched y → F y = F' y) :
    Couples (distM H (random K sk y F)) (distM H (random K sk y F')) fun r r' =>
      r.1 = r'.1 ∧ (∀ y, ¬ Watched y → r.2 y = r'.2 y) ∧ ∀ y, Watched y → r.2 y = F y := by
  have lazy : Couples (distM H (lazily y F)) (distM H (lazily y F')) fun r r' =>
      r.1 = r'.1 ∧ (∀ y, ¬ Watched y → r.2 y = r'.2 y) ∧ ∀ y, Watched y → r.2 y = F y := by
    rw [lawM_lazily, lawM_lazily, ← h y hy]
    cases F y with
    | some v => exact couples_pure ⟨rfl, h, fun _ _ => rfl⟩
    | none =>
      refine (couples_same _).map ?_
      rintro a _ ⟨rfl, -⟩
      refine ⟨rfl, fun y' hy' => ?_, fun y' hy' => update_of_ne (fun e : y' = y => hy (e ▸ hy')) _ _⟩
      by_cases e : y' = y
      · subst e; simp only [update_self]
      · simp only [update_of_ne e, h y' hy']
  cases y with
  | dec a c => exact couples_pure ⟨rfl, h, fun _ _ => rfl⟩
  | table s x => exact lazy
  | named k x => exact lazy
theorem asking_couple (p : Asking N T β) (hp : Makes (¬ Watched ·) p) {F F' : Table N T} (h : ∀ y, ¬ Watched y → F y = F' y) :
    Couples (distM H (p.serve (random K sk) F)) (distM H (p.serve (random K sk) F')) fun r r' =>
      r.1 = r'.1 ∧ Leaf p r.1 ∧ (∀ y, ¬ Watched y → r.2 y = r'.2 y) ∧ ∀ y, Watched y → r.2 y = F y := by
  induction p generalizing F F' with
  | ret a => exact couples_pure ⟨rfl, .ret a, h, fun _ _ => rfl⟩
  | coin n k ih =>
    refine (couples_same _).bind ?_
    rintro i _ ⟨rfl, -⟩
    exact (ih i (hp i) h).mono fun _ _ h => ⟨h.1, .coin i h.2.1, h.2.2⟩
  | ask y k ih =>
    rw [serve_ask, serve_ask, lawM_bind, lawM_bind]
    refine (random_couple y hp.1 h).bind ?_
    rintro ⟨r, F₁⟩ ⟨_, F₂⟩ ⟨rfl, h₁, h₂⟩
    exact (ih r (hp.2 r) h₁).mono fun _ _ h => ⟨h.1, .ask r h.2.1, h.2.2.1, fun y hy => (h.2.2.2 y hy).trans (h₂ y hy)⟩

def Streamy : Input G T → Prop | .pad _ | .share _ | .request .. => True | _ => False
def Plain : Low B N → Prop | .svc (.eval _ x) => ¬ Streamy x | _ => True
def Quiet : Low B N → Prop
  | .svc (.eval _ x) => ¬ Streamy x | .svc (.pair ..) | .svc (.pairC ..) => False
  | .svc _ | .logged .. | .sealed .. => True | _ => False
def Mute : Low B N → Prop | .svc .lose | .svc (.agree ..) | .logged .. => True | _ => False
theorem map_ret' {Q : Type} {R : Q → Type} (k : α → β) (a : α) : k <$> (Coin.Prog.ret a : Coin.Prog Q R α) = Coin.Prog.ret (k a) := rfl
theorem vault_lost (y : Svc N T) (ks sn ho) (l : Bool) : vault f 3 tab y ⟨ks, sn, l, ho⟩ =
    (fun r => (r.1, { r.2 with lost := l || r.2.lost })) <$> vault f 3 tab y ⟨ks, sn, false, ho⟩ := by
  cases y <;> simp only [vault, Vault.add, Vault.flag, Vault.value, Vault.key]
  case eval h x =>
    rw [Functor.map_map]; congr 1; funext a
    cases x <;> cases (ks.getD h (false, Sum.inl 0)).2 <;> simp
  case test h e t =>
    by_cases hc : Vault.Unsent 3 ⟨ks, sn, l, ho⟩ h e
    · rw [if_pos hc, if_pos (show Vault.Unsent 3 ⟨ks, sn, false, ho⟩ h e from hc)]; simp [map_ret']
    · rw [if_neg hc, if_neg (show ¬ Vault.Unsent 3 ⟨ks, sn, false, ho⟩ h e from hc), Functor.map_map]; simp
  case pair s _ _ => cases ho s.sender <;> simp only [] <;> (try split_ifs) <;> simp_all [map_ret']
  case pairC j _ _ _ _ => cases ho j <;> simp [map_ret', _root_.map_bind]
  all_goals simp [map_ret', _root_.map_bind]
theorem makes_value (v : Vault N T) (h : ℕ) {x : Input G T} (hx : ¬ Streamy x) :
    Makes (¬ Watched ·) (v.value f h x) := by
  unfold Vault.value
  cases v.key h with
  | inl k => trivial
  | inr k => exact Makes.call (by cases x <;> simp_all [Watched, Streamy])
theorem makes_opened (a c) (x : Input G T) : Makes (¬ Watched ·) (opened f 3 tab a c x) := by
  unfold opened
  split_ifs
  · exact Makes.call id
  · exact (Makes.call id).map _
theorem makes_vault (y : Svc N T) (hy : Plain (B := B) (.svc y)) (v : Vault N T) : Makes (¬ Watched ·) (vault f 3 tab y v) := by
  cases y with
  | eval h x => exact (makes_value v h hy).map _
  | test h e t => exact Makes.ite trivial ((makes_value v h id).map _)
  | pairC j i own label ct =>
    simp only [vault]; split
    exacts [(makes_opened _ _ _).bind fun _ => trivial, trivial]
  | outside a ct y => exact (makes_opened _ _ _).map _
  | pair s label ct =>
    simp only [vault]; split
    exacts [.ite trivial trivial, trivial]
  | _ => trivial
theorem vault_keys (y : Svc N T) (hy : Quiet (B := B) (.svc y)) (v : Vault N T) {r} (hr : Leaf (vault f 3 tab y v) r) :
    r.2.keys = v.keys := by
  cases y with
  | eval h x => obtain ⟨a, -, rfl⟩ := leaf_map.1 hr; dsimp only; split <;> rfl
  | test h e t =>
    simp only [vault] at hr
    split_ifs at hr
    · exact leaf_pure.1 hr ▸ rfl
    · obtain ⟨a, -, rfl⟩ := leaf_map.1 hr; rfl
  | outside a ct y => obtain ⟨a, -, rfl⟩ := leaf_map.1 hr; rfl
  | pair | pairC => exact hy.elim
  | _ => exact leaf_pure.1 hr ▸ rfl
theorem Sim.call {q : Prop} {y : Low B N} (hy : Plain y) (hq : q → Quiet y) : Sim H K f sk tab q Eq (Coin.call y) (Coin.call y) := by
  rintro ⟨z, ⟨ks, sn, l, ho⟩, F⟩ ⟨_, ⟨_, _, l', _⟩, F'⟩ ⟨rfl, rfl, rfl, rfl, h⟩
  rw [ground_call, ground_call]
  cases y with
  | aim _ | go _ _ | ora _ =>
    simp only [server, lawM_map]
    refine (couples_same _).map ?_
    rintro a _ ⟨rfl, -⟩
    exact ⟨rfl, ⟨rfl, rfl, rfl, rfl, h⟩, fun x => (hq x).elim⟩
  | logged | sealed => exact couples_pure ⟨rfl, ⟨rfl, rfl, rfl, rfl, h⟩, fun _ => .refl _⟩
  | refit => exact couples_pure ⟨rfl, ⟨rfl, rfl, rfl, rfl, h⟩, fun x => (hq x).elim⟩
  | svc y =>
    simp only [server]
    rw [vault_lost y ks sn ho l, vault_lost y ks sn ho l', serve_map, serve_map, Functor.map_map, Functor.map_map, lawM_map, lawM_map]
    refine (asking_couple _ (makes_vault (B := B) y hy _) h).map ?_
    rintro ⟨a, F₁⟩ ⟨_, F₂⟩ ⟨rfl, hl, h₁, h₂⟩
    exact ⟨rfl, ⟨rfl, rfl, rfl, rfl, h₁⟩, fun x => ⟨rfl, vault_keys (B := B) y (hq x) ⟨ks, sn, false, ho⟩ hl, h₂⟩⟩
theorem Sim.makes {q : Prop} {p : Lay B N β} (hp : Makes (fun y => Plain y ∧ (q → Quiet y)) p) : Sim H K f sk tab q Eq p p := by
  induction p with
  | ret a => exact .pure rfl
  | coin n k ih =>
    intro w w' hw
    rw [ground_coin, ground_coin]
    refine (couples_same _).bind ?_
    rintro i _ ⟨rfl, -⟩
    exact ih i (hp i) w w' hw
  | ask y k ih => exact (Sim.call hp.1.1 hp.1.2).same fun r => ih r (hp.2 r)
theorem Sim.plain {p : Lay B N β} (hp : Makes Plain p) : Sim H K f sk tab False Eq p p := by
  refine Sim.makes ?_
  induction p with
  | ret a => trivial
  | coin n k ih => exact fun i => ih i (hp i)
  | ask y k ih => exact ⟨⟨hp.1, False.elim⟩, fun r => ih r (hp.2 r)⟩
theorem Sim.mute {q : Prop} {p : Lay B N β} (hp : Makes Mute p) : Sim H K f sk tab q (fun _ _ => True) p (Pure.pure ()) := by
  induction p with
  | ret a => exact .pure trivial
  | coin n k ih =>
    intro w w' hw g g' hg
    rw [ground_coin, mean_bind]
    exact mean_le _ fun i _ => ih i (hp i) w w' hw g g' hg
  | ask y k ih =>
    intro w w' hw
    have step : Couples (distM H (server K f sk tab false y w)) (PMF.pure w') fun o w'' => w'' = w' ∧ Near o.2 w' ∧ Hold w o.2 := by
      obtain ⟨z, v, F⟩ := w
      cases y with
      | logged => exact couples_pure ⟨rfl, hw, .refl _⟩
      | svc y =>
        cases y with
        | lose | agree => exact couples_pure ⟨rfl, ⟨hw.1, hw.2, hw.3, hw.4, hw.5⟩, ⟨rfl, rfl, fun _ _ => rfl⟩⟩
        | _ => exact hp.1.elim
      | _ => exact hp.1.elim
    rw [ground_ask, ← PMF.pure_bind w' fun w' => ground H K f sk tab false (Pure.pure ()) w']
    refine step.bind ?_
    rintro o _ ⟨rfl, h₁, h₂⟩
    exact (ih o.1 (hp.2 _) _ _ h₁).mono fun _ _ h => ⟨trivial, h.2.1, fun x => h₂.trans (h.2.2 x)⟩
end MoulinUnaided.Whole.Pairwise.OnHosts.Pads
