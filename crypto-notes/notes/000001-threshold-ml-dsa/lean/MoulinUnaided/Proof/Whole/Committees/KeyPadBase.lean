import Moulin.Proof.Engine.BaseLaw
import MoulinUnaided.Proof.Whole.Committees.KeyPlan
open _root_.Common Common.Coin Shared.Circuit Moulin.Base Moulin.Engine
noncomputable section
namespace MoulinUnaided.Whole.Pairwise.OnHosts.Pads
open Classical Finset Function
open scoped ENNReal
variable {G : Setup} {T : Kinds} {α β γ α' β' σ Q : Type} {R : Q → Type} {N : Hosts G} {I₀ Q₀ : Type} {R₀ : Q₀ → Type} {B : Net G T I₀ R₀} [Under B]

def Couples (μ : PMF α) (μ' : PMF β) (r : α → β → Prop) : Prop :=
  ∀ g g' : _ → ℝ≥0∞, (∀ a b, r a b → g a ≤ g' b) → mean μ g ≤ mean μ' g'
theorem Couples.mono {μ : PMF α} {μ' : PMF β} {r r' : α → β → Prop} (h : Couples μ μ' r) (hr : ∀ a b, r a b → r' a b) :
    Couples μ μ' r' := fun g g' hg => h g g' fun a b hab => hg a b (hr a b hab)
theorem Couples.bind {μ : PMF α} {μ' : PMF β} {r : α → β → Prop} {k : α → PMF α'} {k' : β → PMF β'} {r' : α' → β' → Prop}
    (h : Couples μ μ' r) (hk : ∀ a b, r a b → Couples (k a) (k' b) r') : Couples (μ.bind k) (μ'.bind k') r' := fun g g' hg => by
  rw [mean_bind, mean_bind]; exact h _ _ fun a b hab => hk a b hab g g' hg
theorem Couples.map {μ : PMF α} {μ' : PMF β} {r : α → β → Prop} {k : α → α'} {k' : β → β'} {r' : α' → β' → Prop}
    (h : Couples μ μ' r) (hk : ∀ a b, r a b → r' (k a) (k' b)) : Couples (μ.map k) (μ'.map k') r' := fun g g' hg => by
  rw [mean_map, mean_map]; exact h _ _ fun a b hab => hg _ _ (hk a b hab)
theorem couples_pure {a : α} {b : β} {r : α → β → Prop} (h : r a b) : Couples (.pure a) (.pure b) r := fun g g' hg => by
  rw [mean_pure, mean_pure]; exact hg a b h
theorem couples_same (μ : PMF α) : Couples μ μ fun a b => a = b ∧ a ∈ μ.support :=
  fun _ _ hg => mean_mono μ fun a ha => hg a a ⟨rfl, ha⟩
theorem couples_all {μ : PMF α} {μ' : PMF β} {r : α → β → Prop} (h : ∀ a, ∀ b ∈ μ'.support, r a b) : Couples μ μ' r :=
  fun _ _ hg => le_mean μ' fun b hb => mean_le μ fun a _ => hg a b (h a b hb)
theorem Couples.left {μ : PMF α} {μ' : PMF β} {r : α → β → Prop} (h : Couples μ μ' r) :
    Couples μ μ' fun a b => r a b ∧ a ∈ μ.support := fun g g' hg => by
  rw [mean_congr μ (g' := fun a => if a ∈ μ.support then g a else 0) fun a ha => (if_pos ha).symm]
  refine h _ _ fun a b hab => ?_
  split_ifs with ha
  · exact hg a b ⟨hab, ha⟩
  · exact zero_le

def Makes (ok : Q → Prop) : Coin.Prog Q R α → Prop
  | .ret _ => True
  | .coin _ k => ∀ i, Makes ok (k i)
  | .ask x k => ok x ∧ ∀ r, Makes ok (k r)
section
variable {ok : Q → Prop}
theorem Makes.bind {p : Coin.Prog Q R α} {k : α → Coin.Prog Q R β} (hp : Makes ok p) (hk : ∀ a, Makes ok (k a)) : Makes ok (p >>= k) := by
  induction p with
  | ret a => exact hk a
  | coin n f ih => exact fun i => ih i (hp i)
  | ask x f ih => exact ⟨hp.1, fun r => ih r (hp.2 r)⟩
theorem Makes.map (k : α → β) {p : Coin.Prog Q R α} (hp : Makes ok p) : Makes ok (k <$> p) := hp.bind fun _ => trivial
theorem Makes.call {x : Q} (h : ok x) : Makes ok (Coin.call x : Coin.Prog Q R _) := ⟨h, fun _ => trivial⟩
theorem Makes.ite {c : Prop} [Decidable c] {p p' : Coin.Prog Q R α} (h : Makes ok p) (h' : Makes ok p') :
    Makes ok (if c then p else p') := by split_ifs <;> assumption
theorem Makes.each {n : ℕ} {p : Fin n → Coin.Prog Q R α} (h : ∀ i, Makes ok (p i)) : Makes ok (Common.each n p) := by
  induction n with
  | zero => trivial
  | succ n ih => exact (h 0).bind fun _ => (ih fun i => h i.succ).bind fun _ => trivial
theorem Makes.family {ι : Type} [Fintype ι] {p : ι → Coin.Prog Q R α} (h : ∀ i, Makes ok (p i)) : Makes ok (Moulin.Engine.family p) :=
  (Makes.each fun _ => h _).map _
theorem Makes.allM {ι : Type} {p : ι → Coin.Prog Q R Bool} (h : ∀ i, Makes ok (p i)) (l : List ι) : Makes ok (l.allM p) := by
  induction l with
  | nil => trivial
  | cons i l ih => rw [List.allM]; exact (h i).bind fun b => by cases b; exacts [trivial, ih]
end
theorem Makes.pairs {ok : Low B N → Prop} (P : Finset (Party G)) (d : β) {p : Party G → Party G → Lay B N β}
    (h : ∀ a b, Makes ok (p a b)) : Makes ok (OnHosts.pairs P d p) :=
  Makes.family fun a => Makes.family fun b => (h a b).ite trivial

variable (H : Bytes → Out) (K : Kem) (f : Prf G T) (sk : Host N → Bytes) (tab : Slot N → Bytes)
theorem ground_bind (s : Bool) (p : Lay B N β) (k : β → Lay B N γ) (w : Ground B N) :
    ground H K f sk tab s (p >>= k) w = (ground H K f sk tab s p w).bind fun o => ground H K f sk tab s (k o.1) o.2 := by
  simp only [ground, serve_bind, lawM_bind]
theorem ground_map (s : Bool) (k : β → γ) (p : Lay B N β) (w : Ground B N) :
    ground H K f sk tab s (k <$> p) w = (ground H K f sk tab s p w).map fun o => (k o.1, o.2) := by
  simp only [ground, serve_map, lawM_map]
theorem ground_coin (s : Bool) (n : ℕ) (k : Fin (n + 1) → Lay B N β) (w : Ground B N) :
    ground H K f sk tab s (.coin n k) w = (PMF.uniformOfFintype _).bind fun i => ground H K f sk tab s (k i) w := rfl
theorem ground_ask (s : Bool) (y : Low B N) (k : y.Reply → Lay B N β) (w : Ground B N) :
    ground H K f sk tab s (.ask y k) w = (distM H (server K f sk tab s y w)).bind fun o => ground H K f sk tab s (k o.1) o.2 := by
  simp only [ground, serve_ask, lawM_bind]
theorem ground_call (s : Bool) (y : Low B N) (w : Ground B N) :
    ground H K f sk tab s (Coin.call y) w = distM H (server K f sk tab s y w) :=
  (ground_ask H K f sk tab s y _ w).trans (PMF.bind_pure _)
variable {H K f sk tab} {g : Ghost B.sight}
theorem lost_serve (hL : Lawful' H g) (p : Coin.Prog B.Q₀ B.R₀ β) {z : B.σ} (hz : g.lost z) :
    ∀ r ∈ (distM H (p.serve B.answer z)).support, g.lost r.2 := by
  induction p generalizing z with
  | ret a => intro r hr; rw [(PMF.mem_support_pure_iff _ _).1 hr]; exact hz
  | coin n k ih => intro r hr; obtain ⟨i, -, hi⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr; exact ih i hz r hi
  | ask x k ih =>
    intro r hr; rw [serve_ask, lawM_bind] at hr
    obtain ⟨o, ho, hi⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
    exact ih _ (hL.stays x z hz o ho) r hi
theorem lost_server (hL : Lawful' H g) (s : Bool) (y : Low B N) {w : Ground B N} (hw : g.lost w.1.2) :
    ∀ o ∈ (distM H (server K f sk tab s y w)).support, g.lost o.2.1.2 := by
  obtain ⟨z, v, F⟩ := w
  intro o ho
  cases y with
  | aim _ | go _ _ =>
    simp only [server, lawM_map] at ho
    obtain ⟨r, hr, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 ho
    exact lost_serve hL _ hw r hr
  | ora x =>
    simp only [server, lawM_map] at ho
    obtain ⟨r, hr, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 ho
    exact hL.stays x _ hw r hr
  | logged | sealed => rw [(PMF.mem_support_pure_iff _ _).1 ho]; exact hw
  | refit x t n π r => rw [(PMF.mem_support_pure_iff _ _).1 ho]; exact hL.stays' x t n π r z.2 hw
  | svc y =>
    simp only [server, lawM_map] at ho
    obtain ⟨r, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 ho
    exact hw
theorem lost_ground (hL : Lawful' H g) (s : Bool) (p : Lay B N β) {w : Ground B N} (hw : g.lost w.1.2) :
    ∀ o ∈ (ground H K f sk tab s p w).support, g.lost o.2.1.2 := by
  induction p generalizing w with
  | ret a => intro r hr; rw [(PMF.mem_support_pure_iff _ _).1 hr]; exact hw
  | coin n k ih => intro r hr; obtain ⟨i, -, hi⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr; exact ih i hw r hi
  | ask x k ih =>
    intro r hr; rw [ground_ask] at hr
    obtain ⟨o, ho, hi⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
    exact ih _ (lost_server hL s x hw o ho) r hi

def Watched : Ora N T → Prop | .named _ (.pad _) | .named _ (.share _) | .named _ (.request ..) => True | _ => False
structure Near (w w' : Ground B N) : Prop where
  (st : w.1 = w'.1) (keys : w.2.1.keys = w'.2.1.keys) (sent : w.2.1.sent = w'.2.1.sent)
  (host : w.2.1.host = w'.2.1.host) (off : ∀ y, ¬ Watched y → w.2.2 y = w'.2.2 y)
structure Hold (w w' : Ground B N) : Prop where
  (st : w'.1 = w.1) (keys : w'.2.1.keys = w.2.1.keys) (seen : ∀ y, Watched y → w'.2.2 y = w.2.2 y)
theorem Hold.refl (w : Ground B N) : Hold w w := ⟨rfl, rfl, fun _ _ => rfl⟩
theorem Hold.trans {w w' w'' : Ground B N} (h : Hold w w') (h' : Hold w' w'') : Hold w w'' :=
  ⟨h'.st.trans h.st, h'.keys.trans h.keys, fun y hy => (h'.seen y hy).trans (h.seen y hy)⟩
variable (H K f sk tab) in
def Sim (quiet : Prop) (r : β → γ → Prop) (p : Lay B N β) (p' : Lay B N γ) : Prop := ∀ w w', Near w w' →
  Couples (ground H K f sk tab false p w) (ground H K f sk tab false p' w') fun o o' =>
    r o.1 o'.1 ∧ Near o.2 o'.2 ∧ (quiet → Hold w o.2)
variable {q : Prop}
theorem Sim.pure {r : β → γ → Prop} {b : β} {c : γ} (h : r b c) : Sim H K f sk tab q r (Pure.pure b : Lay B N β) (Pure.pure c) :=
  fun w _ hw => couples_pure ⟨h, hw, fun _ => .refl w⟩
theorem Sim.bind {r : β → γ → Prop} {r' : α' → β' → Prop} {p : Lay B N β} {p' : Lay B N γ} {k : β → Lay B N α'}
    {k' : γ → Lay B N β'} (h : Sim H K f sk tab q r p p') (hk : ∀ b c, r b c → Sim H K f sk tab q r' (k b) (k' c)) :
    Sim H K f sk tab q r' (p >>= k) (p' >>= k') := fun w w' hw => by
  rw [ground_bind, ground_bind]
  exact (h w w' hw).bind fun o o' ho => (hk _ _ ho.1 _ _ ho.2.1).mono fun _ _ h' =>
    ⟨h'.1, h'.2.1, fun hq => (ho.2.2 hq).trans (h'.2.2 hq)⟩
theorem Sim.same {p p' : Lay B N β} {k k' : β → Lay B N γ} (h : Sim H K f sk tab q Eq p p')
    (hk : ∀ b, Sim H K f sk tab q Eq (k b) (k' b)) : Sim H K f sk tab q Eq (p >>= k) (p' >>= k') :=
  h.bind fun b _ e => e ▸ hk b
theorem Sim.ite {r : β → γ → Prop} {c : Prop} [Decidable c] {p q' : Lay B N β} {p' q'' : Lay B N γ}
    (h : Sim H K f sk tab q r p p') (h' : Sim H K f sk tab q r q' q'') :
    Sim H K f sk tab q r (if c then p else q') (if c then p' else q'') := by split_ifs <;> assumption
theorem Sim.each {n : ℕ} {p p' : Fin n → Lay B N β} (h : ∀ i, Sim H K f sk tab q Eq (p i) (p' i)) :
    Sim H K f sk tab q Eq (Common.each n p) (Common.each n p') := by
  induction n with
  | zero => exact .pure rfl
  | succ n ih => exact (h 0).same fun _ => (ih fun i => h i.succ).same fun _ => .pure rfl
theorem Sim.family {ι : Type} [Fintype ι] {p p' : ι → Lay B N β} (h : ∀ i, Sim H K f sk tab q Eq (p i) (p' i)) :
    Sim H K f sk tab q Eq (Moulin.Engine.family p) (Moulin.Engine.family p') := (Sim.each fun _ => h _).same fun _ => .pure rfl
theorem Sim.sealed (d : T.D) (i j : Party G) : Sim H K f sk tab q Eq (Coin.call (Low.sealed d i j) : Lay B N _) (Pure.pure 0) :=
  fun w _ hw => by rw [ground_call]; exact couples_pure ⟨rfl, hw, fun _ => .refl w⟩
end MoulinUnaided.Whole.Pairwise.OnHosts.Pads
