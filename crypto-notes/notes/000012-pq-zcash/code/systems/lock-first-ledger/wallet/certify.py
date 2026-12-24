# Round errors of the two shapes, by the exact evaluation of Theorem 1 of the BLAKE3 wallet proof.
import ast, pathlib, re

here = pathlib.Path(__file__).parent
# Load the functions and constants of that page's script, without its tables.
tree = ast.parse((here / '../../../short-proofs/blake3-leaf-proof/shapes.py').read_text())
tree.body = [n for n in tree.body if isinstance(n, (ast.ImportFrom, ast.FunctionDef))
             or isinstance(n, ast.Assign) and getattr(n.targets[0], 'id', '') in ('q', 'G')]
exec(compile(tree, 'shapes.py', 'exec'))

for name, shape in re.findall(r'(HOST|DEVICE)_SHAPE: &str = "([^"]*)"', (here / 'src/lib.rs').read_text()):
    rounds = table(shape, pick(shape))[0]
    print(name.lower(), shape, 'bits %.2f' % lg(max(e for _, e in rounds)), '|', ' '.join('%s %.2f' % (a, lg(e)) for a, e in rounds))
