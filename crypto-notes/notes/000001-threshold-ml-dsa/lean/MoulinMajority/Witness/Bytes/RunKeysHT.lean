import MoulinMajority.Proof.Approvals.GateBase
import MoulinMajority.Proof.ByteCountWire
import MoulinMajority.Witness.OnBytes.RunMachine
open MoulinMajority.Approvals
noncomputable section
namespace MoulinMajority.OnBytes.Witness
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinMajority MoulinMajority.ByteMove.Wit
open MoulinMajority.ByteMove.Run (Tri kit)
open MoulinMajority.Approvals (Path)
variable {β γ ι : Type} {g : Oracles} {h : Bytes → Dig}
  {L : ByteMove.Run.Low ByteMove.Run.Below g h}

abbrev WPre := Wires Tri → ByteMove.Run.Below → Prop
variable (L) in
def HT (Pre : WPre) (p : W Tri β) (Post : β → WPre) : Prop :=
  ∀ w m b w' m', Approvals.Path L.act (p w) m (some b, w') m' → Pre w m → Post b w' m'

theorem ht_conseq {Pre Pre' : WPre} {p : W Tri β} {Post Post' : β → WPre} (u : HT L Pre p Post)
    (a : ∀ w m, Pre' w m → Pre w m) (c : ∀ b w m, Post b w m → Post' b w m) : HT L Pre' p Post' :=
  fun w m b w' m' hp hq => c _ _ _ (u w m b w' m' hp (a _ _ hq))
theorem ht_pure {Pre : WPre} {b : β} {Post : β → WPre} (u : ∀ w m, Pre w m → Post b w m) : HT L Pre (pure b) Post := by
  rintro w m b' w' m' ⟨e, e'⟩ hq
  cases e; subst m'
  exact u _ _ hq
theorem ht_failure {Pre : WPre} {Post : β → WPre} : HT L Pre (failure : W Tri β) Post := by
  rintro w m b' w' m' ⟨e, -⟩; cases e
theorem ht_bind {Pre : WPre} {p : W Tri β} {f : β → W Tri γ} {Mid : β → WPre} {Post : γ → WPre}
    (u : HT L Pre p Mid) (v : ∀ a, HT L (Mid a) (f a) Post) : HT L Pre (p >>= f) Post := by
  intro w m c w' m' hp hq
  rw [Byte.wc_bind_eq] at hp
  obtain ⟨⟨o₁, w₁⟩, m₁, p1, p2⟩ := path_bind.1 hp
  rcases o₁ with _ | a
  · obtain ⟨e, -⟩ := p2; cases e
  · exact v a w₁ m₁ c w' m' p2 (u w m a w₁ m₁ p1 hq)
theorem ht_map {Pre : WPre} {p : W Tri β} {f : β → γ} {Post : γ → WPre} (u : HT L Pre p fun b => Post (f b)) :
    HT L Pre (f <$> p) Post := by
  have e : (f <$> p) = (p >>= fun a => pure (f a)) := rfl
  rw [e]
  exact ht_bind u fun a => ht_pure fun _ _ h => h
theorem ht_down {Pre : WPre} {x : Vault Tri} {Post : x.Reply → WPre}
    (u : ∀ w m y m', Pre w m → L.act x m y m' → Post y w m') : HT L Pre (down x) Post := by
  rintro w m b w' m' ⟨y, m₁, a, e, e'⟩ hq
  cases e; subst m'
  exact u _ _ _ _ hq a
theorem ht_get {Pre : WPre} {Post : Wires Tri → WPre} (u : ∀ w m, Pre w m → Post w w m) :
    HT L Pre (get : W Tri (Wires Tri)) Post := by
  rintro w m b w' m' ⟨e, e'⟩ hq
  cases e; subst m'
  exact u _ _ hq
theorem ht_modify {Pre : WPre} {f : Wires Tri → Wires Tri} {Post : Unit → WPre} (u : ∀ w m, Pre w m → Post () (f w) m) :
    HT L Pre (modify f : W Tri Unit) Post := by
  rintro w m b w' m' ⟨e, e'⟩ hq
  cases e; subst m'
  exact u _ _ hq
theorem ht_set {Pre : WPre} {w₀ : Wires Tri} {Post : Unit → WPre} (u : ∀ w m, Pre w m → Post () w₀ m) :
    HT L Pre (set w₀ : W Tri Unit) Post := by
  rintro w m b w' m' ⟨e, e'⟩ hq
  cases e; subst m'
  exact u _ _ hq
theorem ht_need {Pre : WPre} {p : Prop} {Post : Unit → WPre} (u : ∀ w m, p → Pre w m → Post () w m) :
    HT L Pre (need' p) Post := by
  unfold need'
  split_ifs with hp
  · exact ht_pure fun w m h => u w m hp h
  · exact ht_failure
theorem ht_mapM {Pre : WPre} {f : ι → W Tri β} (u : ∀ i, HT L Pre (f i) fun _ => Pre) :
    ∀ xs : List ι, HT L Pre (xs.mapM f) fun _ => Pre
  | [] => by rw [List.mapM_nil]; exact ht_pure fun _ _ h => h
  | i :: xs => by
    rw [List.mapM_cons]
    exact ht_bind (u i) fun _ => ht_bind (ht_mapM u xs) fun _ => ht_pure fun _ _ h => h
end MoulinMajority.OnBytes.Witness
