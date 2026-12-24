# The translator, from the sources that tools.sh unpacks.
{ charon, aeneas, edited ? true, nixpkgs ? builtins.fetchTarball {
    url = "https://github.com/NixOS/nixpkgs/archive/c59305bab2065cfecc4944690d9eedbb56f3a9fa.tar.gz";
    sha256 = "sha256-69xHQhAeMAD2wDXO7T2pcOZIF9Sga2W+JkmY2a11Ops="; } }:
let
  op = (import nixpkgs { config = { }; overlays = [ ]; }).ocamlPackages;
  src = name: path: builtins.path { inherit name; path = /. + path; filter = p: _: baseNameOf p != "target"; };
  ml = a: op.buildDunePackage ({ version = "pinned"; src = src "charon" charon; doCheck = false; } // a);
  names = ml { pname = "name_matcher_parser"; nativeBuildInputs = [ op.menhir ]; propagatedBuildInputs = with op; [ menhirLib ppx_deriving visitors zarith ]; };
  charon-ml = ml { pname = "charon"; propagatedBuildInputs = with op; [ names logs ppx_deriving unionFind visitors yojson zarith ]; };
in ml {
  pname = "aeneas";
  src = src "aeneas" aeneas;
  sourceRoot = "aeneas/src";
  postPatch = if edited then "bash ${./edits.sh}" else "";
  propagatedBuildInputs = with op; [ charon-ml core_unix domainslib easy_logging ocamlgraph ppx_deriving_yojson progress ];
}
