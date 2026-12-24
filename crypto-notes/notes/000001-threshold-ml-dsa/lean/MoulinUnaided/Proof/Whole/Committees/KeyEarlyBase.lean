import MoulinUnaided.Proof.Whole.Channels.KeyEarlyBase
import MoulinUnaided.Proof.Whole.Committees.KeyPlan
open _root_.Common Common.Coin Moulin.Engine
noncomputable section
namespace MoulinUnaided.Whole.Pairwise.OnHosts
open Classical Finset
variable {Q σ α β ι : Type} {R : Q → Type} {H : Bytes → Out} {h : (x : Q) → σ → M (R x × σ)}

variable {G : Setup} {T : Kinds} {N : Hosts G} {I₀ Q₀ : Type} {R₀ : Q₀ → Type} {B : Net G T I₀ R₀} [Under B] {g : Ghost B.sight} {K : Kem} {f : Prf G T} {sk : Host N → Bytes}
  {tab : Slot N → Bytes} {seals : Bool}
variable (H K f sk tab seals) in
abbrev OnGround (p : Lay B N α) (w : Ground B N) (P : α → Ground B N → Prop) : Prop := Ends' H (server K f sk tab seals) p w P
def Reads (f : Prf G T) (k : Block ⊕ Known G T) (x : Input G T) (r : x.Val) (F F' : Table N T) : Prop := match k with
  | .inl b => r = f b x ∧ F' = F
  | .inr k => F (.named k x) = some r ∧ F' = F ∨ F (.named k x) = none ∧ F' = Function.update F (.named k x) (some r)
def Opens (F F' : Table N T) : Prop := F' = F ∨ ∃ s x r, F (.table s x) = none ∧ F' = Function.update F (.table s x) (some r)
def Did (f : Prf G T) (tab : Slot N → Bytes) : (y : Svc N T) → y.Reply → Vault N T → Table N T → Vault N T → Table N T → Prop
  | .pair s label ct, r, v, F, v', F' => ((∃ b k, (r, v') = v.add b k) ∧
      (v.host s.receiver = some s.slot.1 → (v.host s.sender).isSome → (r, v') = v.add false (.inr (.made
        (min s.receiver s.sender) (max s.receiver s.sender) label (ctx s.sender s.receiver (tab s.slot) ct))))) ∧ F' = F
  | .bind h, _, v, F, v', F' => v' = { v with host := fun j => (v.host j).or (h j) } ∧ F' = F
  | .pairC .., r, v, F, v', F' => (∃ k, (r, v') = v.add true (.inl k)) ∧ Opens F F'
  | .outside .., _, v, F, v', F' => v' = v ∧ Opens F F'
  | .eval h x, r, v, F, v', F' => Reads f (v.key h) x r F F' ∧
      v' = match x, v.key h with | .echo e, .inr k => { v with sent := (k, e) :: v.sent } | _, _ => v
  | .test h e t, r, v, F, v', F' => v' = v ∧ (v.Unsent 3 h e ∧ r = false ∧ F' = F ∨
      ¬ v.Unsent 3 h e ∧ ∃ t' : Block, Reads f (v.key h) (.echo e) t' F F' ∧ r = decide (t = t'))
  | .agree h h', _, v, F, v', F' => v' = (v.flag (v.key h ≠ v.key h')).2 ∧ F' = F
  | .lose, _, v, F, v', F' => v' = (v.flag True).2 ∧ F' = F
  | .read h, r, v, F, v', F' => r = (v.keys[h]?.filter (·.1)).bind (·.2.getLeft?) ∧ v' = v ∧ F' = F
theorem ends_lazily (y : Ora N T) (F : Table N T) : ∀ o ∈ (distM H (lazily y F)).support,
    F y = some o.1 ∧ o.2 = F ∨ F y = none ∧ o.2 = Function.update F y (some o.1) := by
  intro o ho
  unfold lazily at ho
  split at ho
  · next v hv => obtain rfl := (PMF.mem_support_pure_iff _ _).1 ho; exact .inl ⟨hv, rfl⟩
  · next hv =>
    rw [lawM_map] at ho
    obtain ⟨a, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 ho
    exact .inr ⟨hv, rfl⟩
theorem ends_value (v : Vault N T) (h : ℕ) (x : Input G T) (F : Table N T) :
    Ends' H (random K sk) (v.value f h x) F fun r F' => Reads f (v.key h) x r F F' := by
  unfold Vault.value Reads
  cases v.key h with
  | inl b => exact .pure ⟨rfl, rfl⟩
  | inr k => exact .call (ends_lazily (.named k x) F)
theorem ends_opened (a : Host N) (c : Bytes) (x : Input G T) (F : Table N T) :
    Ends' H (random K sk) (opened f 3 tab a c x) F fun _ F' => Opens F F' := by
  unfold opened
  split_ifs with hc
  · refine .call fun o ho => ?_
    obtain ⟨-, e⟩ | ⟨e1, e2⟩ := ends_lazily (.table _ x) F o ho
    · exact .inl e
    · exact .inr ⟨_, _, _, e1, e2⟩
  · refine .map (.call fun o ho => ?_)
    obtain rfl := (PMF.mem_support_pure_iff _ _).1 ho
    exact .inl rfl
theorem ends_vault (y : Svc N T) (v : Vault N T) (F : Table N T) :
    Ends' H (random K sk) (vault f 3 tab y v) F fun r F' => Did f tab y r.1 v F r.2 F' := by
  cases y with
  | pair s label ct =>
    simp only [vault, show (2 : ℕ) ≤ 3 by omega, if_true]
    split
    · exact .ite (fun hc => .pure ⟨⟨⟨_, _, rfl⟩, fun h _ => (hc h).elim⟩, rfl⟩) fun _ => .pure ⟨⟨⟨_, _, rfl⟩, fun _ _ => rfl⟩, rfl⟩
    · next e => exact .pure ⟨⟨⟨_, _, rfl⟩, fun _ h => by rw [e] at h; cases h⟩, rfl⟩
  | pairC j i own label ct =>
    simp only [vault]
    split
    · exact (ends_opened _ _ _ F).bind' fun _ _ h => .pure ⟨⟨_, rfl⟩, h⟩
    · exact .pure ⟨⟨_, rfl⟩, .inl rfl⟩
  | bind h => exact .pure ⟨rfl, rfl⟩
  | outside a ct y => exact .map ((ends_opened _ _ _ F).mono fun _ _ h => ⟨rfl, h⟩)
  | eval h x => exact .map ((ends_value v h x F).mono fun _ _ h' =>
      ⟨h', by dsimp only; generalize v.key h = k; cases x <;> cases k <;> rfl⟩)
  | test h e t =>
    exact .ite (fun hc => .pure ⟨rfl, .inl ⟨hc, rfl, rfl⟩⟩) fun hc => .map ((ends_value v h _ F).mono fun _ _ h =>
      ⟨rfl, .inr ⟨hc, _, h, rfl⟩⟩)
  | agree h h' => exact .pure ⟨rfl, rfl⟩
  | lose => exact .pure ⟨rfl, rfl⟩
  | read h => exact .pure ⟨rfl, rfl, rfl⟩
variable {w : Ground B N}
theorem on_svc (y : Svc N T) (w : Ground B N) :
    OnGround H K f sk tab seals (svc y) w fun r w' => w'.1 = w.1 ∧ Did f tab y r w.2.1 w.2.2 w'.2.1 w'.2.2 := by
  refine .call fun o ho => ?_
  obtain ⟨z, v, F⟩ := w
  simp only [server, lawM_map] at ho
  obtain ⟨r, hr, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 ho
  exact ⟨rfl, ends_vault y v F r hr⟩
theorem on_aim (x : B.Q) (w : Ground B N) : OnGround H K f sk tab seals (Coin.call (Low.aim x)) w fun a w' => w'.2 = w.2 ∧
    w'.1.1 = w.1.1 ∧ (a, w'.1.2) ∈ (distM H ((B.aim x w.1.1).serve B.answer w.1.2)).support := by
  refine .call fun o ho => ?_
  simp only [server, lawM_map] at ho
  obtain ⟨r, hr, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 ho
  exact ⟨rfl, rfl, hr⟩
theorem on_go (x : B.Q) (v : Dealt) (w : Ground B N) : OnGround H K f sk tab seals (Coin.call (Low.go x v)) w fun r w' =>
    w'.2 = w.2 ∧ (r, w'.1) ∈ (B.goes B.below H x v w.1).support := by
  refine .call fun o ho => ?_
  simp only [server, lawM_map] at ho
  obtain ⟨r, hr, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 ho
  exact ⟨rfl, (PMF.mem_support_map_iff _ _ _).2 ⟨r, hr, rfl⟩⟩
theorem on_ora (x : Q₀) (w : Ground B N) : OnGround H K f sk tab seals (Coin.call (Low.ora x)) w fun r w' => w'.2 = w.2 ∧
    w'.1.1 = w.1.1 ∧ (r, w'.1.2) ∈ (distM H (B.answer x w.1.2)).support := by
  refine .call fun o ho => ?_
  simp only [server, lawM_map] at ho
  obtain ⟨r, hr, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 ho
  exact ⟨rfl, rfl, hr⟩
theorem on_logged (i n d x) (w : Ground B N) : OnGround H K f sk tab seals (Coin.call (Low.logged i n d x)) w fun r w' =>
    w' = w ∧ r = decide (B.sight.logged w.1 i n d x) :=
  .call fun _ ho => by obtain rfl := (PMF.mem_support_pure_iff _ _).1 ho; exact ⟨rfl, rfl⟩
theorem on_sealed (d i j) (w : Ground B N) : OnGround H K f sk tab seals (Coin.call (Low.sealed d i j)) w fun r w' =>
    w' = w ∧ r = if seals then B.sight.sealed w.1.2 d i j else 0 :=
  .call fun _ ho => by obtain rfl := (PMF.mem_support_pure_iff _ _).1 ho; exact ⟨rfl, rfl⟩
theorem on_refit (x t n π r) (w : Ground B N) : OnGround H K f sk tab seals (Coin.call (Low.refit x t n π r)) w fun r' w' =>
    w'.2 = w.2 ∧ w'.1.1 = w.1.1 ∧ (r', w'.1.2) = B.sight.refit x t n π (r, w.1.2) :=
  .call fun _ ho => by obtain rfl := (PMF.mem_support_pure_iff _ _).1 ho; exact ⟨rfl, rfl, rfl⟩
theorem lost_stays (hL : Lawful' H g) (p : Lay B N α) (hw : g.lost w.1.2) :
    OnGround H K f sk tab seals p w fun _ w' => g.lost w'.1.2 := by
  refine .keeps (I := fun w : Ground B N => g.lost w.1.2) (fun y ⟨z, v, F⟩ hz o ho => ?_) p hw
  cases y <;> simp only [server, lawM_map] at ho
  case logged | sealed => obtain rfl := (PMF.mem_support_pure_iff _ _).1 ho; exact hz
  case refit => obtain rfl := (PMF.mem_support_pure_iff _ _).1 ho; exact hL.stays' _ _ _ _ _ _ hz
  case svc => obtain ⟨r, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 ho; exact hz
  case ora => obtain ⟨r, hr, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 ho; exact hL.stays _ _ hz r hr
  all_goals obtain ⟨r, hr, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 ho; exact lost_serve hL _ hz r hr
end MoulinUnaided.Whole.Pairwise.OnHosts
