import MoulinTables.Proof.Two.Engine.Digest.Defs

/-! # The real form of the program is the game on digests -/
noncomputable section
namespace MoulinTables.Two.Run.Hashing
open Common Common.KeyOnly Common.Prog Finset Function Classical SeedEngine SeedEngine.Setting SeedEngine.Specified Opened Forest
open _root_.MoulinTables.Two.Wire _root_.MoulinTables.Two.Run.Frame Digests Layer Digest
open MoulinCores.Run.Swap (lift)
variable {p : Profile} {F : Frame p} {C : Finset p.Party} {C' : Sets p.Party p.f} {V : Build (F.setting C C')} {L : Layers V} (G : Digests L) {α : Type}

theorem via_digests {Tag D Q Q' : Type} {R : Q → Type} {R' : Q' → Type} (h : Tag → List D → Prog Q R D) (g : (c : Q) → Prog Q' R' (R c)) (f : Forest Tag) :
    (f.digests h).via g = f.digests fun t ds => (h t ds).via g := by
  induction f with
  | nil => rfl
  | cons t b r ih ih' => simp only [digests, via_bind, via_map, ih, ih']
/-- The oracles of the game. -/
abbrev Four (L : Layers V) := ((L.Ask ⊕ Digests.Ask L) ⊕ Bytes) ⊕ Wire.Table F.R
abbrev Four.Ans : Four L → Type := Two (Two (Two Layers.Ask.Ans G.Ans) fun _ => Out) Table.Val
def Four.to : Four L → (scheme G).A ⊕ (scheme G).Raw
  | .inl (.inl (.inl z)) => .inl (.inl (.inl (.inl z))) | .inl (.inl (.inr z)) => .inr z | .inl (.inr z) => .inl (.inl (.inl (.inr z))) | .inr z => .inl (.inl (.inr z))
def Four.cast : (z : Four L) → (scheme G).Below (z.to G) → z.Ans G
  | .inl (.inl (.inl _)) | .inl (.inl (.inr (.inl _, _))) | .inl (.inl (.inr (.inr _, _))) | .inl (.inr _) | .inr _ => id
abbrev LowAns : V.Call ⊕ (scheme G).A ⊕ (scheme G).Raw → Type := Two (Outer.Ans V.O.Ans) (scheme G).Below
/-- The calls of the game, in the family of the scheme. -/
def top : (c : ((L.Call ⊕ Digests.Ask L) ⊕ Bytes) ⊕ Wire.Table F.R) →
    Prog (V.Call ⊕ (scheme G).A ⊕ (scheme G).Raw) (LowAns G) (Two (Two (Two L.Ans G.Ans) fun _ => Out) Table.Val c)
  | .inl (.inl (.inl (.inl c))) => call (R := LowAns G) (.inl c)
  | .inl (.inl (.inl (.inr z))) => call (R := LowAns G) (.inr (.inl (.inl (.inl (.inl z)))))
  | .inl (.inl (.inr (.inl t, ds))) => call (R := LowAns G) (.inr (.inr (.inl t, ds)))
  | .inl (.inl (.inr (.inr u, ds))) => call (R := LowAns G) (.inr (.inr (.inr u, ds)))
  | .inl (.inr z) => call (R := LowAns G) (.inr (.inl (.inl (.inl (.inr z)))))
  | .inr z => call (R := LowAns G) (.inr (.inl (.inl (.inr z))))
theorem flat (W : Env V.Call (Outer.Ans V.O.Ans)) (x : G.Code α) :
    W.law (aside L.law <| aside G.law <| aside (fun _ => unif Out) <| aside Table.law x) = W.law (aside (scheme G).laws (x.via (top G))) := by
  rw [Layer.law_aside, Layer.law_aside]
  refine congrArg _ (funext fun s => ?_)
  rw [Top.lazy_inner, Top.lazy_inner, Top.lazy_inner, ← lazy_rename (scheme G).laws _ (Four.to G) ?_ (Four.cast G) ?_, via_map, via_serve, serve_via]
  · congr 3; funext c t
    rcases c with (((c | z) | ⟨z | z, ds⟩) | z) | z
    all_goals simp only [lift, drawing, top, via_via, via_map, via_call, via_sample, serve_call, Four.cast, Four.to, id_map]
  · rintro (((z | z) | z) | z) (((y | y) | y) | y) e <;> cases e <;> rfl
  · rintro (((z | ⟨t | u, ds⟩) | z) | z)
    all_goals first | exact (PMF.map_id _).symm | (cases u <;> exact (PMF.map_id _).symm)

theorem top_upon (u : Use L) (z : Z u) : (G.upon u (wood u z)).via (top G) = (own G u z).via (scheme G).realTop := by
  simp only [upon, own, via_call, Scheme.realTop, Digest.Scheme.real, via_bind, via_digests, Digests.ask, port, Digest.Scheme.raw, top]
theorem top_route (c : Big L) : (G.route c).via (top G) = (routeD G c).via (scheme G).realTop := by
  rcases c with ((c | z) | z) | z
  · simp only [Digests.route, routeD, port, via_call, top, Scheme.realTop]
  · rcases z with ⟨k, a | l | v, b⟩ | _ | _ | _
    case pad.list => exact (via_map ..).trans ((congrArg _ (top_upon G (.pad k false b) l)).trans (via_map ..).symm)
    case pad.step => exact (via_map ..).trans ((congrArg _ (top_upon G (.pad k true b) v)).trans (via_map ..).symm)
    all_goals simp only [Digests.route, routeD, port, other, via_call, top, Scheme.realTop, Digest.Scheme.real]
  · simp only [Digests.route, routeD, hashed, other, via_call, top, Scheme.realTop, Digest.Scheme.real]
  · rcases z with z | _ | _ | _ | _ | _ | _
    · cases z
      case body v i j k => exact top_upon G (.body i) (v, j, k)
      case lock v i j k => exact top_upon G (.lock i j) (v, k)
      all_goals simp only [Digests.route, routeD, Wire.look, other, via_call, top, Scheme.realTop, Digest.Scheme.real]
    all_goals simp only [Digests.route, routeD, Wire.look, other, via_call, top, Scheme.realTop, Digest.Scheme.real]
theorem top_routed (x : F.Code L.Call L.Ans α) : (x.via G.route).via (top G) = (x.via (routeD G)).via (scheme G).realTop := by
  rw [via_via, via_via]; exact congrArg (x.via ·) (funext (top_route G))
theorem top_shifted (x : Two.Code p α) : (G.shifted x).via (top G) = (shiftedD G x).via (scheme G).realTop := by
  rw [shifted, shiftedD, via_via, via_via]
  congr 1; funext c
  rcases c with z | z
  · simp only [hashed, other, via_call, top, Scheme.realTop, Digest.Scheme.real]
  · cases z
    case plus κ l i => exact top_upon G (.shift κ i) l
    all_goals rfl
theorem top_ask (z : Digests.Ask L) : (G.ask z).via (top G) = (rawD G z).via (scheme G).realTop := by
  rcases z with ⟨t | u, ds⟩ <;> simp only [Digests.ask, port, rawD, via_call, top, Scheme.realTop, Digest.Scheme.real]
variable (N : ℕ) (key : Key)
theorem top_turn (x : F.Turn C C' L.Post) (s : St L) : (G.turn N key x s).via (top G) = (turnD G N key x s).via (scheme G).realTop := by
  cases x
  case late x =>
    obtain ⟨s, k⟩ := s
    simp only [Digests.turn, turnD, via_ite, via_bind]
    congr 1
    refine congrArg₂ _ (top_shifted G _) (funext fun r => ?_)
    rcases s.desk.note (fun _ => {}) r.2 x r.1 with ⟨D, _ | ⟨j, l⟩⟩
    · rfl
    · simp only [via_bind, via_map]
      exact congrArg₂ _ (top_shifted G _) (funext fun c => congrArg _ (top_routed G _))
  all_goals exact top_routed G _
theorem top_shows (j n i d) (s : F.Home) : (G.shows N j n i d s).via (top G) = (showsD G N j n i d s).via (scheme G).realTop := by
  rw [Digests.shows, showsD]
  cases s.desk.sentAt j n i
  · rfl
  · simp only [Option.elim, via_bind, via_call, via_ite, via_pure, Scheme.realTop, Digest.Scheme.real, via_map, bind_map_left, via_digests, Digests.ask, port, Digest.Scheme.raw, top]
    congr; funext a; congr

theorem realIs : RealIs := by
  intro p F C C' V L G N P W
  rw [Digests.play, flat]
  congr 2
  simp only [bodyD, via_bind, via_sample, via_serve, ← top_routed]
  congr 1; funext key; congr 1; funext w
  refine congrArg₂ _ ?_ ?_
  · congr 1; funext x s
    rcases x with z | x | ⟨t | u, ds⟩ | ⟨j, n, i, d⟩
    · simp only [hostD, via_map, hashed, other, via_call, top, Scheme.realTop, Digest.Scheme.real]
    · exact top_turn G N key x.1 s
    · exact (via_map ..).trans ((congrArg _ (top_ask G (.inl t, ds))).trans (via_map ..).symm)
    · cases u
      case shift κ i =>
        simp only [hostD, via_map, via_ite, via_pure]
        exact congrArg (fun y => _ <$> ite _ _ y) (top_ask G (.inr (.shift κ i), ds))
      all_goals exact (via_map ..).trans ((congrArg _ (top_ask G (.inr _, ds))).trans (via_map ..).symm)
    · exact (via_map ..).trans ((congrArg _ (top_shows G N ..)).trans (via_map ..).symm)
  · funext r
    simp only [last, via_bind, via_accepts', via_pure, hashed, via_call, routeD, other, top, Digest.Scheme.realTop, Digest.Scheme.real]

end MoulinTables.Two.Run.Hashing
